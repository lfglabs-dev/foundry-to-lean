import BalancerReClamm.Model
import Compiler.CompilationModel

namespace BalancerReClamm.Adapter

open Compiler.CompilationModel
open Examples.BalancerReClamm
open Verity
open Verity.FoundrySpec

private def uintParam (name : String) : Param := { name, ty := .uint256 }

private def uintGetter (name : String) : FunctionSpec := {
  name
  params := []
  returnType := some .uint256
  returns := [.uint256]
  isView := true
  body := []
}

private def swapExactInFunction : FunctionSpec := {
  name := "swapExactIn"
  params := [uintParam "rawAmountIn"]
  returnType := none
  body := []
}

/-- Canonical ABI model consumed by the Foundry-to-Lean linker. -/
def spec : CompilationModel := {
  name := "ReClammExactInHandler"
  fields := []
  constructor := none
  functions := [uintGetter "afterProduct", uintGetter "beforeProduct", swapExactInFunction]
}

/-- Fixed deployment/setup state for the example. -/
def foundryInitial : ContractState := withExactInQuote 0 defaultState

def receiverIdentity : String :=
  "foundry/ReClammInvariant.t.sol:ReClammInvariant.handler"

/-- Runtime getter semantics for the imported Solidity invariant. -/
def foundryModel : Model := {
  uintGetters := [
    {
      abiSignature := receiverIdentity ++ "::afterProduct()"
      width := .w256
      read := fun state => .value (state.storage afterProductSlot)
    },
    {
      abiSignature := receiverIdentity ++ "::beforeProduct()"
      width := .w256
      read := fun state => .value (state.storage beforeProductSlot)
    }
  ]
  boolGetters := []
}

/-- The sole selected action. Arity-one calls use their first fuzzed uint256 argument. -/
def exactInHandler : Handler := {
  abiSignature := receiverIdentity ++ "::swapExactIn(uint256)"
  parameterCount := 1
  run := fun args state => .success () (withExactInQuote (args.headD 0) state)
}

/-- Exact selected Foundry action set. -/
def foundryHandlers : Handlers := [exactInHandler]

end BalancerReClamm.Adapter
