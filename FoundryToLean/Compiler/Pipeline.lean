import FoundryToLean.Compiler.Toolchain
import FoundryToLean.Compiler.Decoder
import FoundryToLean.Compiler.Lowering
import FoundryToLean.Compiler.Linkage

namespace Compiler.FoundrySpec

open Compiler.CompilationModel

private def configDiagnostic : Diagnostic := {
  code := "FS_CONFIG_FAIL_ON_REVERT"
  stage := .config
  reason := "Effective Forge invariant.fail_on_revert is false"
  remedy := "Set `[invariant] fail_on_revert = true` for the selected Forge profile."
}

private def abiByDeclaration? (decoded : DecodedSolc) (declarationId : Nat) : Option AbiFunction :=
  (decoded.contracts.flatMap (·.abi)).find? fun entry => entry.declarationId == some declarationId

private def getterSurfaces (decoded : DecodedSolc) (bindings : List GetterBinding) :
    List SelectedSurface :=
  bindings.filterMap fun binding =>
    (abiByDeclaration? decoded binding.declarationId).map fun function => {
      role := .getter
      receiverIdentity := binding.receiverIdentity
      function
    }

private def expressionGetterIds : SolidityExpr → List Nat
  | .getterCall declarationId _ arguments _ _ =>
      declarationId :: arguments.flatMap expressionGetterIds
  | .cast _ inner _ => expressionGetterIds inner
  | .binary _ _ lhs rhs _ _ => expressionGetterIds lhs ++ expressionGetterIds rhs
  | .unary _ inner _ _ => expressionGetterIds inner
  | _ => []

private def invariantGetterIds (invariant : SolidityInvariant) : List Nat :=
  invariant.boundaries.flatMap fun boundary => expressionGetterIds boundary.condition
  |>.mergeSort (· < ·) |>.eraseDups

private structure PlannedInvariant where
  plan : InvariantPlan
  diagnostics : List Diagnostic

private def planInvariant (decoded : DecodedSolc) (discovered : DiscoveredImport)
    (model : CompilationModel) (failOnRevert : Bool)
    (invariant : SolidityInvariant) : PlannedInvariant :=
  let actionSignatures := discovered.actions.map (·.runtimeKey) |>.mergeSort (· < ·) |>.eraseDups
  let lowered := lowerInvariant discovered.getters actionSignatures failOnRevert invariant
  let getterIds := invariantGetterIds invariant
  let referencedBindings := discovered.getters.filter fun binding => getterIds.contains binding.declarationId
  let getterSignatures := match lowered with
    | .ok spec => spec.selectedGetterSignatures
    | .error _ => referencedBindings.map (·.runtimeKey) |>.mergeSort (· < ·) |>.eraseDups
  let selected := getterSurfaces decoded referencedBindings ++ discovered.actions
  let linkage := linkModel model selected
  let loweringDiagnostics := match lowered with
    | .ok _ => []
    | .error diagnostics => diagnostics
  {
    plan := {
      name := invariant.name
      source := invariant.source
      spec := match lowered with | .ok spec => some spec | .error _ => none
      getterSignatures
      actionSignatures
      linkage := linkage.results
    }
    diagnostics := sortDiagnostics (loweringDiagnostics ++ linkage.diagnostics)
  }

/-- Build the deterministic full import plan after pinned source compilation.
Every discovered invariant receives a linkage result for every referenced getter
and every action from the explicitly selected handler/actor contracts. -/
def buildImportPlan (output : ToolchainOutput) (request : DiscoveryRequest)
    (model : CompilationModel) : ImportPlan :=
  match decodeSolcOutput output with
  | .error diagnostics => {
      solcVersion := output.solcVersion
      forgeVersion := output.forgeVersion
      failOnRevert := output.config.failOnRevert
      effectiveInvariantConfig := output.config.invariant
      invariants := []
      diagnostics := sortDiagnostics diagnostics
    }
  | .ok decoded =>
      let discovered := discoverImport decoded request
      let planned := discovered.invariants.map
        (planInvariant decoded discovered model output.config.failOnRevert)
      let configDiagnostics := if output.config.failOnRevert then [] else [configDiagnostic]
      {
        solcVersion := output.solcVersion
        forgeVersion := output.forgeVersion
        failOnRevert := output.config.failOnRevert
        effectiveInvariantConfig := output.config.invariant
        invariants := planned.map (·.plan) |>.mergeSort fun lhs rhs => lhs.name < rhs.name
        diagnostics := sortDiagnostics <| configDiagnostics ++ discovered.diagnostics ++
          planned.flatMap (·.diagnostics)
      }

/-- Decode, discover, and lower without requiring a Verity model. This powers
the inspect compatibility command; import/check still require exact linkage. -/
def buildInspectionPlan (output : ToolchainOutput) (request : DiscoveryRequest) : ImportPlan :=
  match decodeSolcOutput output with
  | .error diagnostics => {
      solcVersion := output.solcVersion
      forgeVersion := output.forgeVersion
      failOnRevert := output.config.failOnRevert
      effectiveInvariantConfig := output.config.invariant
      invariants := []
      diagnostics := sortDiagnostics diagnostics
    }
  | .ok decoded =>
      let discovered := discoverImport decoded request
      let planned := discovered.invariants.map fun invariant =>
        let actionSignatures := discovered.actions.map (·.runtimeKey) |>.mergeSort (· < ·) |>.eraseDups
        let lowered := lowerInvariant discovered.getters actionSignatures
          output.config.failOnRevert invariant
        let getterIds := invariantGetterIds invariant
        (({
          name := invariant.name
          source := invariant.source
          spec := match lowered with | .ok spec => some spec | .error _ => none
          getterSignatures := getterIds.eraseDups.filterMap fun declarationId =>
            (discovered.getters.find? fun getter => getter.declarationId == declarationId).map
              (·.runtimeKey)
          actionSignatures := discovered.actions.map (·.runtimeKey)
          linkage := []
        } : InvariantPlan),
        match lowered with | .ok _ => [] | .error diagnostics => diagnostics)
      let configDiagnostics := if output.config.failOnRevert then [] else [configDiagnostic]
      {
        solcVersion := output.solcVersion
        forgeVersion := output.forgeVersion
        failOnRevert := output.config.failOnRevert
        effectiveInvariantConfig := output.config.invariant
        invariants := planned.map (·.1) |>.mergeSort fun lhs rhs => lhs.name < rhs.name
        diagnostics := sortDiagnostics <| configDiagnostics ++ discovered.diagnostics ++
          planned.flatMap (·.2)
      }

/-- End-to-end source-only import: invoke the pinned tools, decode/discover/lower,
and strictly link against the canonical Verity compilation model. -/
def runImportPipeline (toolchain : ToolchainRequest) (discovery : DiscoveryRequest)
    (model : CompilationModel) : IO ImportPlan := do
  match ← invokePinnedToolchain toolchain with
  | .ok output => pure (buildImportPlan output discovery model)
  | .error diagnostics => pure {
      solcVersion := "<unavailable>"
      forgeVersion := "<unavailable>"
      failOnRevert := false
      effectiveInvariantConfig := Lean.Json.mkObj []
      invariants := []
      diagnostics := sortDiagnostics diagnostics
    }

end Compiler.FoundrySpec
