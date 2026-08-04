import FoundryToLean.Semantics

namespace Verity.FoundrySpecTest

open Verity
open Verity.FoundrySpec

private def emptyModel : Model := {
  uintGetters := []
  boolGetters := []
}

private def typedVersionedSpec : FoundrySpecIR := {
  version := .v1
  source := {
    path := "test/Invariant.t.sol"
    startLine := 1
    startColumn := 1
    endLine := 1
    endColumn := 24
  }
  invariantName := "invariant_typed"
  checks := [.assert (.bool true) "typed invariant failed"]
  selectedGetterSignatures := []
  selectedHandlerSignatures := []
  failOnRevert := true
}

/-! Typed/versioned IR: the assertion constructor accepts only `Expr Bool`. -/

example : typedVersionedSpec.valid := by
  simp [typedVersionedSpec, FoundrySpecIR.valid, currentVersion]

/-! V1 expression semantics: casts, arithmetic, booleans, and view reverts. -/

example (literal : UIntLiteral .w8) : literal.val < UIntWidth.w8.modulus :=
  literal.isLt

example :
    evalExpr emptyModel defaultState (.cast .w8 (.uint .w16 ⟨257, by decide⟩)) =
      .value (1 : Uint256) := by
  rfl

example :
    evalExpr emptyModel defaultState
        (.add .checked .w8 (.uint .w8 ⟨255, by decide⟩)
          (.uint .w8 ⟨1, by decide⟩)) =
      .failure (.callRevert "uint8 addition overflow") := by
  rfl

example :
    evalExpr emptyModel defaultState
        (.add .wrapping .w8 (.uint .w8 ⟨255, by decide⟩)
          (.uint .w8 ⟨1, by decide⟩)) =
      .value (0 : Uint256) := by
  rfl

example :
    evalExpr emptyModel defaultState
        (.sub .checked .w8 (.uint .w8 ⟨0, by decide⟩)
          (.uint .w8 ⟨1, by decide⟩)) =
      .failure (.callRevert "uint8 subtraction underflow") := by
  rfl

example :
    evalExpr emptyModel defaultState
        (.sub .wrapping .w8 (.uint .w8 ⟨0, by decide⟩)
          (.uint .w8 ⟨1, by decide⟩)) =
      .value (255 : Uint256) := by
  rfl

example :
    evalExpr emptyModel defaultState
        (.mul .checked .w8 (.uint .w8 ⟨16, by decide⟩)
          (.uint .w8 ⟨16, by decide⟩)) =
      .failure (.callRevert "uint8 multiplication overflow") := by
  rfl

example :
    evalExpr emptyModel defaultState
        (.div .w8 (.uint .w8 ⟨7, by decide⟩)
          (.uint .w8 ⟨0, by decide⟩)) =
      .failure (.callRevert "uint8 division by zero") := by
  rfl

example :
    evalExpr emptyModel defaultState
        (.mod .w8 (.uint .w8 ⟨7, by decide⟩)
          (.uint .w8 ⟨4, by decide⟩)) =
      .value (3 : Uint256) := by
  rfl

example :
    evalExpr emptyModel defaultState
        (.and (.bool false) (.boolGetter "unlinked()")) = .value false := by
  rfl

private def revertingViewModel : Model := {
  uintGetters := []
  boolGetters := [{
    abiSignature := "paused()"
    read := fun _ => .revert "paused"
  }]
}

example :
    evalExpr revertingViewModel defaultState (.boolGetter "paused()") =
      .failure (.callRevert "paused(): paused") := by
  rfl

/-! Assertion boundaries preserve the three semantically distinct failures. -/

example :
    evalBoundary emptyModel defaultState (.assert (.bool false) "assert") =
      .failure (.assertFail "assert") := by
  rfl

example :
    evalBoundary emptyModel defaultState (.require (.bool false) "require") =
      .failure (.callRevert "require") := by
  rfl

example :
    evalBoundary emptyModel defaultState (.assume (.bool false) "assume") =
      .failure (.assumeFail "assume") := by
  rfl

example : resultSatisfies true (.failure (.assumeFail "discard")) := by
  trivial

example : ¬ resultSatisfies true (.failure (.callRevert "failed call")) := by
  simp [resultSatisfies]

/-! Parameterized ContractResult traces retain values and raw revert states. -/

inductive TestCall where
  | succeeds
  | reverts
  deriving Repr, DecidableEq

private def testTraceModel : ContractTraceModel TestCall Nat where
  step := fun call state =>
    match call with
    | .succeeds => .success 7 state
    | .reverts => .revert "rollback" state

example (pre post : ContractState) :
    (TraceEntry.mk TestCall.succeeds pre (ContractResult.success 7 post)).postState = post := by
  rfl

example (pre rollback : ContractState) :
    (TraceEntry.mk TestCall.reverts pre
      (ContractResult.revert "rollback" rollback : ContractResult Nat)).postState = rollback := by
  rfl

example :
    ((runTrace testTraceModel defaultState [.succeeds]).head?.map
      fun entry => entry.result.getValue?) = some (some 7) := by
  rfl

example :
    ((runTrace testTraceModel defaultState [.reverts]).head?.map
      fun entry => entry.result.getValue?) = some none := by
  rfl

/-! Unit witnesses for every first-class obligation type. -/

private theorem successPreserves :
    PreservationObligation (fun _ => True) testTraceModel .succeeds := by
  intro _pre _value _post _hInvariant _hResult
  trivial

private theorem successDoesNotRevert :
    NonReversionObligation testTraceModel .succeeds := by
  intro pre
  exact ⟨7, pre, rfl⟩

private theorem revertPreservesPreState :
    ReversionPreservationObligation testTraceModel .reverts := by
  intro pre _message rollback hResult
  cases hResult
  rfl

private theorem everyCallPreserves (call : TestCall) :
    PreservationObligation (fun _ => True) testTraceModel call := by
  intro _pre _value _post _hInvariant _hResult
  trivial

private theorem everyRevertPreservesPreState (call : TestCall) :
    ReversionPreservationObligation testTraceModel call := by
  cases call with
  | succeeds =>
      intro pre message rollback hResult
      simp [testTraceModel] at hResult
  | reverts => exact revertPreservesPreState

/-! The generic theorem applies to a mixed success/revert finite trace. -/

example :
    TraceInvariant (fun _ => True) testTraceModel defaultState
      [.succeeds, .reverts, .succeeds] := by
  apply finiteTrace_invariant
  · trivial
  · intro call _hMember
    exact everyCallPreserves call
  · intro call _hMember
    exact everyRevertPreservesPreState call

/-! The strong theorem additionally uses the non-reversion obligation. -/

example :
    TraceInvariant (fun _ => True) testTraceModel defaultState [.succeeds] ∧
      TraceNonReverting testTraceModel defaultState [.succeeds] := by
  apply finiteTrace_sound
  · trivial
  · intro call hMember
    simp only [List.mem_singleton] at hMember
    subst call
    exact successPreserves
  · intro call hMember
    simp only [List.mem_singleton] at hMember
    subst call
    exact everyRevertPreservesPreState .succeeds
  · intro call hMember
    simp only [List.mem_singleton] at hMember
    subst call
    exact successDoesNotRevert

end Verity.FoundrySpecTest