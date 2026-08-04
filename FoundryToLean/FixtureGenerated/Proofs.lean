import FoundryToLean.FixtureGenerated.FoundryGenerated

namespace FoundryToLean.FixtureGenerated.Proofs

open Verity
open Verity.FoundrySpec
open FoundryToLean.Fixture
open FoundryToLean.Fixture.FoundryGenerated

/-- User-owned proof: the local setup state satisfies the imported invariant. -/
theorem invariant_count_initial : invariant_x95_countInitialObligation := by
  simp [invariant_x95_countInitialObligation, invariant_x95_countInvariant,
    invariant_x95_countSpec, foundryInitial, foundryModel, invariantHolds,
    FoundrySpecIR.valid, resultSatisfies, evalChecks, evalBoundary, evalExpr,
    EvalResult.bind, findUIntGetter?, UIntWidth.normalize, evalLe, defaultState]

/-- User-owned proof: both parameterized handlers preserve the imported
invariant for every ABI-shaped argument list. -/
theorem invariant_count_preservation : invariant_x95_countPreservationObligation := by
  intro handler hHandler args hArity
  simp [foundryHandlers] at hHandler
  rcases hHandler with hHandler | hHandler <;> subst handler
  · intro pre value post hInvariant hStep
    simp [handlerTraceModel, ContractTraceModel.ofContract, zeroingHandler] at hStep
    obtain ⟨rfl, rfl⟩ := hStep
    simp [invariant_x95_countInvariant, invariant_x95_countSpec, foundryModel,
      invariantHolds, FoundrySpecIR.valid, resultSatisfies, evalChecks,
      evalBoundary, evalExpr, EvalResult.bind, findUIntGetter?,
      UIntWidth.normalize, evalLe, withZeroCount]
  · intro pre value post hInvariant hStep
    simp [handlerTraceModel, ContractTraceModel.ofContract, zeroingHandler] at hStep
    obtain ⟨rfl, rfl⟩ := hStep
    simp [invariant_x95_countInvariant, invariant_x95_countSpec, foundryModel,
      invariantHolds, FoundrySpecIR.valid, resultSatisfies, evalChecks,
      evalBoundary, evalExpr, EvalResult.bind, findUIntGetter?,
      UIntWidth.normalize, evalLe, withZeroCount]

/-- User-owned proof: selected handlers do not revert under their ABI arities. -/
theorem invariant_count_nonreversion : invariant_x95_countNonReversionObligation := by
  intro handler hHandler args hArity
  simp [foundryHandlers] at hHandler
  rcases hHandler with hHandler | hHandler <;> subst handler
  · intro pre
    exact ⟨(), withZeroCount pre, rfl⟩
  · intro pre
    exact ⟨(), withZeroCount pre, rfl⟩

end FoundryToLean.FixtureGenerated.Proofs
