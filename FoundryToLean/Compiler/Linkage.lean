import Compiler.CompilationModel.AbiHelpers
import FoundryToLean.Compiler.Types

namespace Compiler.FoundrySpec

open Compiler.CompilationModel

private structure ModelSurface where
  name : String
  signature : String
  selector : Nat
  inputs : List String
  outputs : List String
  stateMutability : String
  abiError : Option String

private def modelOutputs (fn : FunctionSpec) : List String × Option String :=
  match functionReturns fn with
  | .ok outputs => (outputs.map paramTypeToSolidityString, none)
  | .error error => ([], some error)

private def modelSurface (model : CompilationModel) : List ModelSurface :=
  (model.functions.filter fun fn => !fn.isInternal && !isInteropEntrypointName fn.name).map fun fn =>
    let signature := functionSignature fn
    let (outputs, abiError) := modelOutputs fn
    {
      name := fn.name
      signature
      selector := Compiler.keccak256_first_4_bytes signature
      inputs := fn.params.map fun param => paramTypeToSolidityString param.ty
      outputs
      stateMutability := functionStateMutability fn
      abiError
    }

private def mutabilityMatches (selected : SelectedSurface) (modelMutability : String) : Bool :=
  selected.function.stateMutability == modelMutability

private def resultKey (result : LinkageResult) : String :=
  result.role.label ++ "\u0000" ++ result.receiverIdentity ++ "\u0000" ++ result.soliditySignature

private def selectedDiagnostic (selected : SelectedSurface) (code reason remedy : String) : Diagnostic := {
  code
  stage := .link
  source := some selected.function.source
  reason
  remedy
}

private def missingCode : SurfaceRole → String
  | .getter => "FS_LINK_GETTER_MISSING"
  | .action => "FS_LINK_ACTION_MISSING"

private def missingReason (selected : SelectedSurface) : String :=
  s!"Selected {selected.role.label} {selected.runtimeKey} has no model entry"

private def linkOne (surface : List ModelSurface) (selected : SelectedSurface) :
    LinkageResult × Option Diagnostic :=
  let soliditySignature := selected.function.signature
  let soliditySelector := selected.function.selector
  let solidityInputs := selected.function.inputs.map (·.typeName)
  let solidityOutputs := selected.function.outputs.map (·.typeName)
  let base (matched : Bool) (modelEntry : Option ModelSurface)
      (diagnosticCode : Option String := none) : LinkageResult := {
    role := selected.role
    receiverIdentity := selected.receiverIdentity
    soliditySignature
    soliditySelector
    solidityInputs
    solidityOutputs
    solidityStateMutability := selected.function.stateMutability
    modelSignature := modelEntry.map (·.signature)
    modelSelector := modelEntry.map (·.selector)
    modelStateMutability := modelEntry.map (·.stateMutability)
    matched
    diagnosticCode
  }
  let exactEntries := surface.filter fun entry => entry.signature == soliditySignature
  if exactEntries.length > 1 then
    let code := "FS_LINK_MODEL_AMBIGUOUS"
    let entry := exactEntries.head?
    (base false entry (some code), some <| selectedDiagnostic selected code
      s!"Selected {selected.role.label} {soliditySignature} matches multiple model entries"
      "Keep exactly one model function for each selected canonical Solidity signature.")
  else match exactEntries.head? with
  | some entry =>
      if entry.selector != soliditySelector then
        let code := "FS_LINK_SELECTOR_MISMATCH"
        (base false (some entry) (some code), some <| selectedDiagnostic selected code
          s!"Selector mismatch for {soliditySignature}: Solidity {soliditySelector}, model {entry.selector}"
          "Use the exact canonical Solidity signature in the Verity model.")
      else if entry.inputs != solidityInputs then
        let code := "FS_LINK_PARAMETER_TYPES"
        (base false (some entry) (some code), some <| selectedDiagnostic selected code
          s!"Parameter types differ for selected {selected.role.label} {soliditySignature}"
          "Make the model parameter types exactly equal to the Solidity ABI types.")
      else if let some error := entry.abiError then
        let code := "FS_LINK_MODEL_ABI_INVALID"
        (base false (some entry) (some code), some <| selectedDiagnostic selected code
          s!"The model ABI for {entry.signature} is invalid: {error}"
          "Resolve conflicting model return declarations before linking the selected surface.")
      else if entry.outputs != solidityOutputs then
        let code := "FS_LINK_OUTPUT_TYPES"
        (base false (some entry) (some code), some <| selectedDiagnostic selected code
          s!"Return types differ for selected {selected.role.label} {soliditySignature}"
          "Make the model return types exactly equal to the Solidity ABI output types.")
      else if !mutabilityMatches selected entry.stateMutability then
        let code := "FS_LINK_MUTABILITY"
        (base false (some entry) (some code), some <| selectedDiagnostic selected code
          (s!"Selected {selected.role.label} {soliditySignature} has Solidity mutability " ++
            s!"{selected.function.stateMutability} but model mutability {entry.stateMutability}")
          "Make the model mutability exactly equal to the selected Solidity ABI mutability.")
      else
        (base true (some entry), none)
  | none =>
      match surface.find? fun entry => entry.name == selected.function.name with
      | some entry =>
          let code := "FS_LINK_PARAMETER_TYPES"
          (base false (some entry) (some code), some <| selectedDiagnostic selected code
            s!"Selected {selected.role.label} {soliditySignature} differs from model signature {entry.signature}"
            "Make the selector and canonical parameter types exactly equal; overloads are not guessed.")
      | none =>
          match surface.find? fun entry => entry.selector == soliditySelector with
          | some entry =>
              let code := "FS_LINK_SELECTOR_COLLISION"
              (base false (some entry) (some code), some <| selectedDiagnostic selected code
                s!"Selected {selected.role.label} {soliditySignature} collides with model selector for {entry.signature}"
                "Resolve the selector collision; names and canonical parameter types must also match.")
          | none =>
              let code := missingCode selected.role
              (base false none (some code), some <| selectedDiagnostic selected code
                (missingReason selected)
                s!"Add the exact selected {selected.role.label} to the model; selected entries are never omitted.")

/-- Strict, fail-closed linkage of every selected getter/action against a model.
A model may be partial outside `selected`, but every selected item always receives
one deterministic result and must match selector, input types, output types, and
state mutability. -/
def linkModel (model : CompilationModel) (selected : List SelectedSurface) : LinkageReport :=
  let surface := modelSurface model
  let linked := selected.map (linkOne surface)
  {
    modelName := model.name
    results := linked.map Prod.fst |>.mergeSort fun lhs rhs => resultKey lhs < resultKey rhs
    diagnostics := sortDiagnostics (linked.filterMap Prod.snd)
  }

end Compiler.FoundrySpec
