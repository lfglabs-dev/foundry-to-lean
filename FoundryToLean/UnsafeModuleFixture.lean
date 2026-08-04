import Compiler.CompilationModel

namespace FoundryToLean.UnsafeModuleFixture

open Compiler.CompilationModel

/-- Regression fixture: dynamically loaded model constants must never be unsafe. -/
unsafe def spec : CompilationModel := {
  name := "unsafe-fixture"
  fields := []
  constructor := none
  functions := []
}

end FoundryToLean.UnsafeModuleFixture
