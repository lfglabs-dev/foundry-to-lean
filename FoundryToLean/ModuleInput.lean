import Lean
import Compiler.CompilationModel

namespace FoundryToLean.ModuleInput

open Lean
open Compiler.CompilationModel

private def validModuleComponent (component : String) : Bool :=
  match component.toList with
  | [] => false
  | first :: rest => Lean.isIdFirst first && rest.all Lean.isIdRest

/-- Parse a dotted Lean module name from CLI input. -/
def parseModuleName (raw : String) : Except String Name := do
  let trimmed := raw.trimAscii.toString
  if trimmed.isEmpty then
    throw "Module name cannot be empty"
  let parts := trimmed.splitOn "."
  if parts.any (fun part => !validModuleComponent part) then
    throw s!"Invalid module name: {raw}"
  pure <| parts.foldl Name.str Name.anonymous

/-- Resolve the canonical `<owner>.spec` constant, including flattened modules
whose final two components are identical. -/
def specNameOfModule (moduleName : Name) : Name :=
  let parts := moduleName.toString.splitOn "."
  let ownerParts :=
    match parts.reverse with
    | leaf :: parent :: rest =>
        if leaf == parent then (parent :: rest).reverse else parts
    | _ => parts
  let owner := ownerParts.foldl Name.str Name.anonymous
  owner ++ `spec

private unsafe def evalSpecConst (env : Environment) (specName : Name) :
    Except String CompilationModel := do
  match env.find? specName with
  | none => throw s!"Imported module does not define '{specName}'"
  | some info =>
      if info.isUnsafe then
        throw s!"FS_MODEL_UNSAFE: refusing to evaluate unsafe model constant '{specName}'"
  match unsafe env.evalConstCheck CompilationModel {}
      ``Compiler.CompilationModel.CompilationModel specName with
  | .ok spec => pure spec
  | .error _ =>
      throw s!"Unable to evaluate '{specName}' as Compiler.CompilationModel.CompilationModel"

private def packageSearchRoots : IO SearchPath := do
  let packagesRoot : System.FilePath := ".lake/packages"
  if !(← packagesRoot.isDir) then
    pure []
  else
    let mut roots : SearchPath := []
    for entry in (← packagesRoot.readDir) do
      let root := entry.path / ".lake" / "build" / "lib" / "lean"
      if ← root.isDir then
        roots := roots.concat root
    pure roots

/-- Import consumer modules with an isolated search path, restoring the process
search path afterward. Explicit consumer roots are authoritative: the current
repository and its package cache are not fallback locations for a missing
consumer module. With no explicit roots, the local project remains available for
the standalone fixture and unit tests. -/
unsafe def loadEnvironmentFromModulesWithSearchRoots (moduleNames : List Name)
    (extraSearchRoots : SearchPath := []) : IO (Except String Environment) := do
  try
    let sysroot ← Lean.findSysroot
    Lean.initSearchPath sysroot
    let originalSearchPath ← searchPathRef.get
    let builtinSearchPath ← Lean.getBuiltinSearchPath sysroot
    let searchRoots ← if extraSearchRoots.isEmpty then do
        let localRoot : System.FilePath := ".lake/build/lib/lean"
        let localRoots := if ← localRoot.isDir then [localRoot] else []
        let dependencyRoots ← packageSearchRoots
        pure (localRoots ++ dependencyRoots ++ originalSearchPath)
      else
        pure (extraSearchRoots ++ builtinSearchPath)
    searchPathRef.set searchRoots
    try
      let env ← Lean.importModules
        (moduleNames.toArray.map fun moduleName => { module := moduleName }) {}
        (loadExts := false)
      pure (.ok env)
    catch error =>
      pure (.error error.toString)
    finally
      searchPathRef.set originalSearchPath
  catch error =>
    pure (.error s!"FS_MODEL_SEARCH_IO: {error}")

/-- Dynamically evaluate canonical consumer CompilationModels. -/
unsafe def loadSpecsFromModulesWithSearchRoots (moduleNames : List Name)
    (extraSearchRoots : SearchPath := []) : IO (Except String (List CompilationModel)) := do
  match ← loadEnvironmentFromModulesWithSearchRoots moduleNames extraSearchRoots with
  | .error error => pure (.error error)
  | .ok env =>
      pure <| moduleNames.mapM fun moduleName =>
        evalSpecConst env (specNameOfModule moduleName)

end FoundryToLean.ModuleInput
