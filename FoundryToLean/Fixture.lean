import Compiler.CompilationModel
import FoundryToLean.Semantics
import Verity.EVM.Uint256

namespace FoundryToLean.Fixture

open Compiler.CompilationModel
open Verity
open Verity.FoundrySpec

/-- Regression fixture: dynamic model loading must not execute consumer module
initializers. The CLI test sets this variable and verifies no sentinel is written. -/
initialize
  match ← IO.getEnv "FOUNDRY_TO_LEAN_TEST_INIT_SENTINEL" with
  | some path => IO.FS.writeFile path "initializer executed\n"
  | none => pure ()

private def uintParam (name : String) : Param := { name, ty := .uint256 }

private def countFunction : FunctionSpec := {
  name := "count"
  params := []
  returnType := some .uint256
  returns := [.uint256]
  isView := true
  body := []
}

private def setZeroFunction : FunctionSpec := {
  name := "setZero"
  params := [uintParam "value"]
  returnType := none
  body := []
}

private def resetZeroFunction : FunctionSpec := {
  name := "resetZero"
  params := [uintParam "value"]
  returnType := none
  body := []
}

/-- Canonical compiler model used for ABI linkage by the native importer. -/
def spec : CompilationModel := {
  name := "FoundryFixture"
  fields := []
  constructor := none
  functions := [countFunction, setZeroFunction, resetZeroFunction]
}

/-- Foundry deployment/setup state convention. -/
def foundryInitial : ContractState := defaultState

/-- Runtime getter semantics used by generated logical invariant definitions. -/
def foundryModel : Model := {
  uintGetters := [{
    abiSignature := "InvariantHarness.sol:Harness.target::count()"
    width := .w256
    read := fun state => .value (state.storage 0)
  }]
  boolGetters := []
}

def withZeroCount (state : ContractState) : ContractState :=
  { state with storage := fun slot => if slot == 0 then 0 else state.storage slot }

def zeroingHandler (signature : String) : Handler := {
  abiSignature := signature
  parameterCount := 1
  run := fun _ state => .success () (withZeroCount state)
}

/-- Exact selected Foundry action set. Both handlers are parameterized and use
ContractResult semantics through Contract.run, including rollback on revert. -/
def foundryHandlers : Handlers :=
  [zeroingHandler "InvariantHarness.sol:Harness.target::resetZero(uint256)",
    zeroingHandler "InvariantHarness.sol:Harness.target::setZero(uint256)"]

end FoundryToLean.Fixture
