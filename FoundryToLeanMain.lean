import FoundryToLean.Compiler.Emitter
import FoundryToLean.Compiler.Pipeline
import FoundryToLean.Compiler.Report
import FoundryToLean.ModuleInput
import FoundryToLean.SecureIO
import Lean
namespace Compiler.FoundrySpec.Main

open Lean
open Compiler.CompilationModel
open Compiler.FoundrySpec
open Verity
open Verity.FoundrySpec

inductive Command where
  | inspect
  | report
  | generate
  | check
  deriving Repr, DecidableEq

structure CliArgs where
  command : Command
  root : System.FilePath := "."
  sources : List String := []
  invariantContract : String := ""
  targetContracts : List String := []
  targetSelectors : List String := []
  modelModule : Option String := none
  ownerNamespace : Option String := none
  leanProject : Option System.FilePath := none
  outDir : System.FilePath := "FoundryGenerated"
  deriving Repr

structure LoadedConventions where
  initial : ContractState
  runtimeModel : Verity.FoundrySpec.Model
  handlers : Handlers

private def usage : String :=
  "verity-foundry <inspect|report|import|check> --root <foundry-root> " ++
  "--source <solidity-source>... --invariant-contract <path:Contract|Contract> " ++
  "--target-contract <path:Contract|Contract>... [--target-selector <abi-signature>]... " ++
  "[--model <Lean.Module> --namespace <Lean.Namespace> " ++
  "--lean-project <path> --out-dir <path>]"

private def parseCommand : String → Except String Command
  | "inspect" => .ok .inspect
  | "report" => .ok .report
  | "import" => .ok .generate
  | "check" => .ok .check
  | value => .error s!"unknown command '{value}'\n{usage}"

private def parseOptions : List String → CliArgs → Except String CliArgs
  | [], config => .ok config
  | "--root" :: value :: rest, config =>
      parseOptions rest { config with root := value }
  | "--source" :: value :: rest, config =>
      parseOptions rest { config with sources := config.sources ++ [value] }
  | "--invariant-contract" :: value :: rest, config =>
      parseOptions rest { config with invariantContract := value }
  | "--target-contract" :: value :: rest, config =>
      parseOptions rest { config with targetContracts := config.targetContracts ++ [value] }
  | "--target-selector" :: value :: rest, config =>
      parseOptions rest { config with targetSelectors := config.targetSelectors ++ [value] }
  | "--model" :: value :: rest, config =>
      parseOptions rest { config with modelModule := some value }
  | "--namespace" :: value :: rest, config =>
      parseOptions rest { config with ownerNamespace := some value }
  | "--lean-project" :: value :: rest, config =>
      parseOptions rest { config with leanProject := some value }
  | "--out-dir" :: value :: rest, config =>
      parseOptions rest { config with outDir := value }
  | option :: _, _ => .error s!"unknown or incomplete option '{option}'\n{usage}"

private def parseArgs (args : List String) : Except String CliArgs := do
  let (commandText, rest) ← match args with
    | [] => throw usage
    | "--help" :: _ => throw usage
    | command :: rest => pure (command, rest)
  let command ← parseCommand commandText
  let config ← parseOptions rest { command := command }
  if config.sources.isEmpty then
    throw "at least one --source is required"
  if config.invariantContract.isEmpty then
    throw "--invariant-contract is required"
  if config.targetContracts.isEmpty then
    throw "at least one --target-contract is required"
  if command != .inspect && config.modelModule.isNone then
    throw s!"--model is required for {commandText}"
  pure config

private def ownerOfModule (moduleName : Lean.Name) : Lean.Name :=
  (FoundryToLean.ModuleInput.specNameOfModule moduleName).getPrefix

private def modelDiagnostic (code reason remedy : String) : Diagnostic := {
  code
  stage := .link
  source := none
  reason
  remedy
}

private def externalSearchRoots (leanProject : Option System.FilePath) :
    IO (Except Diagnostic SearchPath) := do
  match leanProject with
  | none => pure (.ok [])
  | some project =>
      try
        let canonicalProject ← IO.FS.realPath project
        let root := canonicalProject / ".lake" / "build" / "lib" / "lean"
        if !(← root.isDir) then
          pure (.error <| modelDiagnostic "FS_MODEL_SEARCH_PATH"
            s!"Lean consumer build output is missing: {root}"
            "Build the --lean-project first, then retry with its canonical project root.")
        else
          let packages := canonicalProject / ".lake" / "packages"
          let mut roots : SearchPath := [← IO.FS.realPath root]
          if ← packages.isDir then
            for entry in (← packages.readDir) do
              let dependencyRoot := entry.path / ".lake" / "build" / "lib" / "lean"
              if ← dependencyRoot.isDir then
                roots := roots.concat (← IO.FS.realPath dependencyRoot)
          pure (.ok roots)
      catch error =>
        pure (.error <| modelDiagnostic "FS_MODEL_SEARCH_PATH"
          s!"Could not resolve Lean consumer search roots for {project}: {error}"
          "Pass an existing, readable --lean-project and build it before importing the model.")

private def outputDiagnostic (code reason remedy : String) : Diagnostic := {
  code
  stage := .emit
  source := none
  reason
  remedy
}

private structure OutputLocation where
  root : System.FilePath
  relativeDir : System.FilePath

/-- Bind output operations to a canonical trusted root and a normalized relative
directory. Descriptor-relative no-follow traversal happens inside `SecureIO`. -/
private def resolveOutputLocation (config : CliArgs) :
    IO (Except Diagnostic OutputLocation) := do
  if config.outDir.toString.isEmpty || config.outDir.isAbsolute ||
      config.outDir.components.any fun component => component == ".." then
    return .error <| outputDiagnostic "FS_OUTPUT_PATH_INVALID"
      s!"Output directory must be project-relative and may not traverse parents: {config.outDir}"
      "Pass a normalized relative --out-dir beneath --lean-project (or the current project root)."
  try
    let root ← IO.FS.realPath (config.leanProject.getD ".")
    if !(← root.isDir) then
      return .error <| outputDiagnostic "FS_OUTPUT_PATH_INVALID"
        s!"Lean project root is not a directory: {root}"
        "Pass an existing Lean project directory."
    pure (.ok { root, relativeDir := config.outDir })
  catch error =>
    pure (.error <| outputDiagnostic "FS_OUTPUT_PATH_INVALID"
      s!"Could not resolve the trusted Lean project root: {error}"
      "Check --lean-project and its directory permissions.")

private unsafe def evalConvention (env : Environment) (typeName constName : Lean.Name)
    (α : Type) : Except String α := do
  match env.find? constName with
  | none => throw s!"FS_MODEL_CONVENTION_MISSING: imported module does not define {constName}"
  | some info =>
      if info.isUnsafe then
        throw s!"FS_MODEL_UNSAFE: refusing to evaluate unsafe model convention {constName}"
  match unsafe env.evalConstCheck α {} typeName constName with
  | .ok value => pure value
  | .error _ =>
      throw s!"FS_MODEL_CONVENTION_TYPE: {constName} does not have the required type {typeName}"

private unsafe def loadConventions (moduleName owner : Lean.Name)
    (searchRoots : SearchPath) : IO (Except String LoadedConventions) := do
  match ← FoundryToLean.ModuleInput.loadEnvironmentFromModulesWithSearchRoots [moduleName] searchRoots with
  | .error error => pure (.error error)
  | .ok env => pure do
      let initial ← evalConvention env ``Verity.ContractState
        (Lean.Name.str owner "foundryInitial") ContractState
      let runtimeModel ← evalConvention env ``Verity.FoundrySpec.Model
        (Lean.Name.str owner "foundryModel") Verity.FoundrySpec.Model
      let handlers ← evalConvention env ``Verity.FoundrySpec.Handlers
        (Lean.Name.str owner "foundryHandlers") Handlers
      pure { initial, runtimeModel, handlers }

private def linkDiagnostic (code reason remedy : String) : Diagnostic := {
  code
  stage := .link
  source := none
  reason
  remedy
}

private def diagnosticForModelError (fallbackCode error : String) : Diagnostic :=
  let code := if error.startsWith "FS_MODEL_UNSAFE" then "FS_MODEL_UNSAFE"
    else if error.startsWith "FS_MODEL_SEARCH_IO" then "FS_MODEL_SEARCH_IO"
    else if error.startsWith "FS_MODEL_CONVENTION_MISSING" then "FS_MODEL_CONVENTION_MISSING"
    else if error.startsWith "FS_MODEL_CONVENTION_TYPE" then "FS_MODEL_CONVENTION_TYPE"
    else fallbackCode
  modelDiagnostic code error
    "Build the requested consumer module and ensure it defines safe canonical model conventions with the required types."

private def duplicateStrings (values : List String) : List String :=
  values.foldl (fun duplicates value =>
    if values.count value > 1 && !duplicates.contains value then duplicates ++ [value]
    else duplicates) []

private def validateConventions (plan : ImportPlan) (loaded : LoadedConventions) : List Diagnostic :=
  let getterResults := plan.invariants.flatMap (·.linkage) |>.filter fun result =>
    result.role == .getter
  let actionResults := plan.invariants.flatMap (·.linkage) |>.filter fun result =>
    result.role == .action
  let runtimeKey (result : LinkageResult) := result.receiverIdentity ++ "::" ++ result.soliditySignature
  let getters := getterResults.map runtimeKey |>.mergeSort (· < ·) |>.eraseDups
  let actions := actionResults.map runtimeKey |>.mergeSort (· < ·) |>.eraseDups
  let runtimeGetterSignatures :=
    (loaded.runtimeModel.uintGetters.map (·.abiSignature) ++
      loaded.runtimeModel.boolGetters.map (·.abiSignature)).mergeSort (· < ·)
  let handlerSignatures := loaded.handlers.map (·.abiSignature) |>.mergeSort (· < ·)
  let duplicateGetterDiagnostics := duplicateStrings runtimeGetterSignatures |>.map fun signature =>
    linkDiagnostic "FS_MODEL_FOUNDRY_GETTER_DUPLICATE"
      s!"foundryModel defines getter {signature} more than once"
      "Expose each selected canonical getter signature exactly once."
  let missingGetterDiagnostics := getters.filterMap fun signature =>
    if runtimeGetterSignatures.contains signature then none else
    some <| linkDiagnostic "FS_MODEL_FOUNDRY_GETTER_MISSING"
      s!"foundryModel omits selected getter {signature}"
      "Add the exact getter to foundryModel; selected dependencies may never be omitted."
  let getterTypeDiagnostics := getterResults.filterMap fun result =>
    let boolMatches := loaded.runtimeModel.boolGetters.any
      (·.abiSignature == runtimeKey result)
    let uintWidths := loaded.runtimeModel.uintGetters.filter
      (·.abiSignature == runtimeKey result) |>.map fun getter =>
        s!"uint{getter.width.bits}"
    let typeMatches := match result.solidityOutputs with
      | ["bool"] => boolMatches && uintWidths.isEmpty
      | [expected] => !boolMatches && uintWidths == [expected]
      | _ => false
    if typeMatches then none else
      some <| linkDiagnostic "FS_MODEL_FOUNDRY_GETTER_TYPE"
        s!"foundryModel getter {result.soliditySignature} does not match linked output {reprStr result.solidityOutputs}"
        "Expose the getter in the bool or exact-width uint collection matching the canonical Solidity output."
  let handlerSetDiagnostics :=
    if handlerSignatures == actions then [] else
      [linkDiagnostic "FS_MODEL_FOUNDRY_HANDLER_SET"
        s!"foundryHandlers signatures {reprStr handlerSignatures} do not exactly match selected actions {reprStr actions}"
        "Define one foundryHandlers entry for every selected action and no unselected entries."]
  let handlerArityDiagnostics := actionResults.filterMap fun result =>
    match loaded.handlers.find? (·.abiSignature == runtimeKey result) with
    | none => none
    | some handler =>
        if handler.parameterCount == result.solidityInputs.length then none else
          some <| linkDiagnostic "FS_MODEL_FOUNDRY_HANDLER_ARITY"
            s!"Handler {handler.abiSignature} declares arity {handler.parameterCount}, expected {result.solidityInputs.length}"
            "Set parameterCount to the canonical Solidity ABI input count."
  sortDiagnostics <| duplicateGetterDiagnostics ++ missingGetterDiagnostics ++
    getterTypeDiagnostics ++ handlerSetDiagnostics ++ handlerArityDiagnostics

private def printDiagnostics (diagnostics : List Diagnostic) : IO Unit :=
  IO.eprintln (renderDiagnosticsJson diagnostics)

private def planSpecs (plan : ImportPlan) : List FoundrySpecIR :=
  plan.invariants.filterMap (·.spec)

private def atomicWrite (location : OutputLocation) (artifact : GeneratedArtifact) :
    IO (Except Diagnostic Unit) := do
  let destination := location.root / location.relativeDir / artifact.relativePath
  try
    FoundryToLean.SecureIO.writeFileAtomicBeneath location.root location.relativeDir
      artifact.relativePath.toString artifact.content
    pure (.ok ())
  catch error =>
    let code := if error.toString.contains "FS_SECURE_PATH" then
        "FS_OUTPUT_PATH_INVALID"
      else
        "FS_OUTPUT_WRITE"
    pure (.error <| outputDiagnostic code
      s!"Could not atomically write generated artifact {destination}: {error}"
      "Check output-directory permissions and retry; no partial artifact was installed.")

private def checkArtifact (location : OutputLocation) (artifact : GeneratedArtifact) :
    IO (Except Diagnostic Bool) := do
  let relativePath := location.relativeDir / artifact.relativePath
  let destination := location.root / relativePath
  try
    let existing ← FoundryToLean.SecureIO.readFileBeneath location.root relativePath
    if existing == artifact.content then pure (.ok true)
    else
      IO.eprintln s!"FS_CHECK_MISMATCH: generated artifact is stale or hand-edited: {destination}"
      pure (.ok false)
  catch error =>
    if error.toString.contains "No such file or directory" then
      IO.eprintln s!"FS_CHECK_MISSING: generated artifact does not exist: {destination}"
      pure (.ok false)
    else
      let code := if error.toString.contains "FS_SECURE_PATH" then
          "FS_OUTPUT_PATH_INVALID"
        else
          "FS_OUTPUT_READ"
      pure (.error <| outputDiagnostic code
        s!"Could not read generated artifact {destination}: {error}"
        "Use a readable regular artifact reached without symlinks beneath the Lean project root.")

private def loadToolchain (config : CliArgs) : IO (Except (List Diagnostic) ToolchainOutput) :=
  invokePinnedToolchain {
    root := config.root
    sources := config.sources
  }

private def discoveryRequest (config : CliArgs) : DiscoveryRequest := {
  invariantContract := config.invariantContract
  targetContracts := config.targetContracts
  targetSelectors := config.targetSelectors
  enforceStaticTargets := true
}

private unsafe def runLinked (config : CliArgs) (output : ToolchainOutput) : IO UInt32 := do
  let rawModule := config.modelModule.getD ""
  let moduleName ← match FoundryToLean.ModuleInput.parseModuleName rawModule with
    | .ok value => pure value
    | .error error =>
        printDiagnostics [modelDiagnostic "FS_MODEL_MODULE_NAME" error
          "Pass a valid dotted Lean module name in --model."]
        return 1
  let owner ← match config.ownerNamespace with
    | some raw => match FoundryToLean.ModuleInput.parseModuleName raw with
        | .ok value => pure value
        | .error error =>
            printDiagnostics [modelDiagnostic "FS_MODEL_NAMESPACE_NAME" error
              "Pass a valid dotted Lean namespace in --namespace."]
            return 1
    | none => pure (ownerOfModule moduleName)
  let roots ← match ← externalSearchRoots config.leanProject with
    | .ok value => pure value
    | .error diagnostic => printDiagnostics [diagnostic]; return 1
  let models ← match ← FoundryToLean.ModuleInput.loadSpecsFromModulesWithSearchRoots [moduleName] roots with
    | .ok values => pure values
    | .error error => printDiagnostics [diagnosticForModelError "FS_MODEL_LOAD" error]; return 1
  let model ← match models with
    | [value] => pure value
    | _ =>
        printDiagnostics [modelDiagnostic "FS_MODEL_LOAD"
          "Expected exactly one canonical model from the requested module"
          "Pass exactly one --model module defining the canonical spec constant."]
        return 1
  let plan := buildImportPlan output (discoveryRequest config) model
  let conventions ← match ← loadConventions moduleName owner roots with
    | .ok value => pure value
    | .error error => printDiagnostics [diagnosticForModelError "FS_MODEL_LOAD" error]; return 1
  let conventionDiagnostics := validateConventions plan conventions
  let diagnostics := sortDiagnostics (plan.diagnostics ++ conventionDiagnostics)
  if !diagnostics.isEmpty then
    printDiagnostics diagnostics
    return 1
  match config.command with
  | .report =>
      IO.println (renderImportPlanText plan)
      return 0
  | .generate | .check =>
      let artifact := renderGeneratedLean moduleName owner (planSpecs plan)
      let location ← match ← resolveOutputLocation config with
        | .ok value => pure value
        | .error diagnostic => printDiagnostics [diagnostic]; return 1
      if config.command == .check then
        match ← checkArtifact location artifact with
        | .error diagnostic => printDiagnostics [diagnostic]; return 1
        | .ok true => IO.println (renderImportPlanJson plan); return 0
        | .ok false => return 1
      else
        match ← atomicWrite location artifact with
        | .error diagnostic => printDiagnostics [diagnostic]; return 1
        | .ok _ => IO.println (renderImportPlanJson plan); return 0
  | .inspect => return 2

private unsafe def run (config : CliArgs) : IO UInt32 := do
  let output ← match ← loadToolchain config with
    | .ok value => pure value
    | .error diagnostics => printDiagnostics diagnostics; return 1
  if config.command == .inspect then
    let plan := buildInspectionPlan output (discoveryRequest config)
    IO.println (renderImportPlanJson plan)
    return if plan.diagnostics.isEmpty then 0 else 1
  runLinked config output

unsafe def main (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error error => IO.eprintln error; return 2
  | .ok config => run config

end Compiler.FoundrySpec.Main

unsafe def main (args : List String) : IO UInt32 :=
  Compiler.FoundrySpec.Main.main args
