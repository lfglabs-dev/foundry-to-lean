import FoundryToLean.ModuleInput
import FoundryToLean.UnsafeModuleFixture

namespace FoundryToLean.ModuleInputTest

private def expect (label : String) (condition : Bool) : IO Unit :=
  if condition then IO.println s!"✓ {label}"
  else throw <| IO.userError s!"FAILED: {label}"

private def rejects (raw : String) : Bool :=
  match ModuleInput.parseModuleName raw with
  | .error _ => true
  | .ok _ => false

unsafe def runTests : IO Unit := do
  expect "ordinary dotted model modules are accepted"
    (match ModuleInput.parseModuleName "Example.CounterModel" with
      | .ok name => name == `Example.CounterModel
      | .error _ => false)
  expect "empty module components are rejected" (rejects "Example..Model")
  expect "filesystem traversal is rejected" (rejects "../Model")
  expect "filesystem separators are rejected" (rejects "Example/Model")
  let unsafeResult ← ModuleInput.loadSpecsFromModulesWithSearchRoots
    [`FoundryToLean.UnsafeModuleFixture]
  expect "unsafe model constants are rejected before evaluation"
    (match unsafeResult with
      | .error error => error.contains "FS_MODEL_UNSAFE"
      | .ok _ => false)

#eval runTests

end FoundryToLean.ModuleInputTest
