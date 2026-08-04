import BalancerReClamm.Generated.FoundryGenerated

namespace BalancerReClamm.Proofs

open Verity
open Verity.FoundrySpec
open Examples.BalancerReClamm
open BalancerReClamm.Adapter
open BalancerReClamm.Adapter.FoundryGenerated

/-- User-owned proof that the fixed setup state satisfies the imported invariant. -/
theorem invariant_product_initial :
    invariant_x95_productDoesNotDecreaseInitialObligation := by
  simp [invariant_x95_productDoesNotDecreaseInitialObligation,
    invariant_x95_productDoesNotDecreaseInvariant,
    invariant_x95_productDoesNotDecreaseSpec, foundryInitial, foundryModel,
    receiverIdentity,
    invariantHolds, FoundrySpecIR.valid, resultSatisfies, evalChecks,
    evalBoundary, evalExpr, EvalResult.bind, findUIntGetter?,
    UIntWidth.normalize, evalLe, withExactInQuote, beforeProductSlot,
    afterProductSlot, productBeforeValue, productAfterValue, productAfter,
    productBefore, quoteExactIn, normalizedAmountIn, totalBalanceA,
    totalBalanceB, balanceA, balanceB, virtualBalanceA, virtualBalanceB,
    maxAmountIn]

/-- User-owned proof that every ABI-shaped exact-in action preserves the product. -/
theorem invariant_product_preservation :
    invariant_x95_productDoesNotDecreasePreservationObligation := by
  intro handler hHandler args hArity
  simp [foundryHandlers] at hHandler
  subst handler
  intro pre value post hInvariant hStep
  simp [handlerTraceModel, ContractTraceModel.ofContract, exactInHandler] at hStep
  obtain ⟨rfl, rfl⟩ := hStep
  have hProduct := productAfter_ge_productBefore (args.headD 0)
  have hProductValue :
      productBeforeValue.val ≤ (productAfterValue (args.headD 0)).val := by
    simpa only [productBeforeValue, productAfterValue] using hProduct
  have hProductEval :
      productBeforeValue.val ≤ (productAfterValue (args.head?.getD 0)).val := by
    rw [← List.headD_eq_head?]
    exact hProductValue
  simp [invariant_x95_productDoesNotDecreaseInvariant,
    invariant_x95_productDoesNotDecreaseSpec, foundryModel,
    receiverIdentity,
    invariantHolds, FoundrySpecIR.valid, resultSatisfies, evalChecks,
    evalBoundary, evalExpr, EvalResult.bind, findUIntGetter?,
    evalLe, hProductEval]

/-- User-owned proof that the bounded scalar handler never reverts. -/
theorem invariant_product_nonreversion :
    invariant_x95_productDoesNotDecreaseNonReversionObligation := by
  intro handler hHandler args hArity
  simp [foundryHandlers] at hHandler
  subst handler
  intro pre
  exact ⟨(), withExactInQuote (args.headD 0) pre, rfl⟩

end BalancerReClamm.Proofs
