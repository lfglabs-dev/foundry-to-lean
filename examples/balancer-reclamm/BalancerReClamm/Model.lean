import FoundryToLean.Semantics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Examples.BalancerReClamm

open Verity
open Verity.FoundrySpec

/-!
This scalar model is adapted from the upstream Verity benchmark at commit
`9ec4adc4424b039797c44c61760c0668b6a79afc`:

* exact-in quote: https://github.com/lfglabs-dev/verity-benchmark/blob/9ec4adc4424b039797c44c61760c0668b6a79afc/Benchmark/Cases/Balancer/ReClammSwapRounding/Contract.lean#L123-L142
* fixed-virtual-balance product: https://github.com/lfglabs-dev/verity-benchmark/blob/9ec4adc4424b039797c44c61760c0668b6a79afc/Benchmark/Cases/Balancer/ReClammSwapRounding/Specs.lean#L17-L30
* exact-in rounding lemma: https://github.com/lfglabs-dev/verity-benchmark/blob/9ec4adc4424b039797c44c61760c0668b6a79afc/Benchmark/Cases/Balancer/ReClammSwapRounding/Proofs.lean#L70-L83
-/

def balanceA : Nat := 1_000
def balanceB : Nat := 1_000
def virtualBalanceA : Nat := 1_000
def virtualBalanceB : Nat := 1_000
def maxAmountIn : Nat := 1_000

def totalBalanceA : Nat := balanceA + virtualBalanceA
def totalBalanceB : Nat := balanceB + virtualBalanceB

def normalizedAmountIn (rawAmountIn : Uint256) : Nat :=
  rawAmountIn.val % (maxAmountIn + 1)

/-- Exact-in A -> B quote. Natural-number division is the required round-down. -/
def quoteExactIn (rawAmountIn : Uint256) : Nat :=
  totalBalanceB * normalizedAmountIn rawAmountIn /
    (totalBalanceA + normalizedAmountIn rawAmountIn)

def productBefore : Nat := totalBalanceA * totalBalanceB

def productAfter (rawAmountIn : Uint256) : Nat :=
  (totalBalanceA + normalizedAmountIn rawAmountIn) *
    (totalBalanceB - quoteExactIn rawAmountIn)

private theorem productBefore_lt_modulus :
    productBefore < Verity.Core.Uint256.modulus := by
  norm_num [productBefore, totalBalanceA, totalBalanceB, balanceA, balanceB,
    virtualBalanceA, virtualBalanceB, Verity.Core.Uint256.modulus,
    Verity.Core.UINT256_MODULUS]

theorem productAfter_lt_modulus (rawAmountIn : Uint256) :
    productAfter rawAmountIn < Verity.Core.Uint256.modulus := by
  have hAmount : normalizedAmountIn rawAmountIn ≤ maxAmountIn := by
    have h := Nat.mod_lt rawAmountIn.val (by decide : 0 < 1_001)
    exact Nat.lt_succ_iff.mp (by simpa [normalizedAmountIn, maxAmountIn] using h)
  have hLeft : totalBalanceA + normalizedAmountIn rawAmountIn ≤ 3_000 := by
    simpa [totalBalanceA, balanceA, virtualBalanceA, maxAmountIn] using
      Nat.add_le_add_left hAmount 2_000
  have hRight : totalBalanceB - quoteExactIn rawAmountIn ≤ 2_000 := by
    change totalBalanceB - quoteExactIn rawAmountIn ≤ totalBalanceB
    exact Nat.sub_le totalBalanceB (quoteExactIn rawAmountIn)
  calc
    productAfter rawAmountIn ≤ 3_000 * 2_000 := by
      unfold productAfter
      exact Nat.mul_le_mul hLeft hRight
    _ < Verity.Core.Uint256.modulus := by
      norm_num [Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS]

def productBeforeValue : Uint256 := ⟨productBefore, productBefore_lt_modulus⟩

def productAfterValue (rawAmountIn : Uint256) : Uint256 :=
  ⟨productAfter rawAmountIn, productAfter_lt_modulus rawAmountIn⟩

@[simp] theorem normalize_productBeforeValue :
    UIntWidth.normalize .w256 productBeforeValue = productBeforeValue := by
  apply Verity.Core.Uint256.ext
  change productBefore % (2 ^ 256) % Verity.Core.UINT256_MODULUS = productBefore
  have hPow : productBefore < 2 ^ 256 := by
    simpa only [Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS] using
      productBefore_lt_modulus
  have hCore : productBefore < Verity.Core.UINT256_MODULUS := by
    simpa only [Verity.Core.Uint256.modulus] using productBefore_lt_modulus
  rw [Nat.mod_eq_of_lt hPow, Nat.mod_eq_of_lt hCore]

@[simp] theorem normalize_productAfterValue (rawAmountIn : Uint256) :
    UIntWidth.normalize .w256 (productAfterValue rawAmountIn) =
      productAfterValue rawAmountIn := by
  apply Verity.Core.Uint256.ext
  change productAfter rawAmountIn % (2 ^ 256) % Verity.Core.UINT256_MODULUS =
    productAfter rawAmountIn
  have hPow : productAfter rawAmountIn < 2 ^ 256 := by
    simpa only [Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS] using
      productAfter_lt_modulus rawAmountIn
  have hCore : productAfter rawAmountIn < Verity.Core.UINT256_MODULUS := by
    simpa only [Verity.Core.Uint256.modulus] using productAfter_lt_modulus rawAmountIn
  rw [Nat.mod_eq_of_lt hPow, Nat.mod_eq_of_lt hCore]

private theorem exactInProductNondecreasing
    (x y dx q : Nat)
    (hQuoteRoundsDown : q * (x + dx) ≤ y * dx) :
    (x + dx) * (y - q) ≥ x * y := by
  have hQuote : (x + dx) * q ≤ y * dx := by
    rw [Nat.mul_comm]
    exact hQuoteRoundsDown
  have hExpand : (x + dx) * (y - q) = (x + dx) * y - (x + dx) * q := by
    exact Nat.mul_sub_left_distrib (x + dx) y q
  have hLe : x * y + (x + dx) * q ≤ (x + dx) * y := by
    nlinarith
  have hMain : x * y ≤ (x + dx) * y - (x + dx) * q :=
    Nat.le_sub_of_add_le hLe
  rw [hExpand]
  exact hMain

/-- Rounding the exact-in output down cannot decrease the fixed-virtual-balance product. -/
theorem productAfter_ge_productBefore (rawAmountIn : Uint256) :
    productAfter rawAmountIn ≥ productBefore := by
  apply exactInProductNondecreasing
  simpa [quoteExactIn] using Nat.div_mul_le_self
    (totalBalanceB * normalizedAmountIn rawAmountIn)
    (totalBalanceA + normalizedAmountIn rawAmountIn)

def beforeProductSlot : Nat := 0
def afterProductSlot : Nat := 1

/-- Runtime transition matching the bounded Solidity quote action. -/
def withExactInQuote (rawAmountIn : Uint256) (state : ContractState) : ContractState :=
  { state with storage := fun slot =>
      if slot == beforeProductSlot then productBeforeValue
      else if slot == afterProductSlot then productAfterValue rawAmountIn
      else state.storage slot }

@[simp] theorem withExactInQuote_before (rawAmountIn : Uint256) (state : ContractState) :
    (withExactInQuote rawAmountIn state).storage beforeProductSlot = productBeforeValue := by
  simp [withExactInQuote, beforeProductSlot, afterProductSlot]

@[simp] theorem withExactInQuote_after (rawAmountIn : Uint256) (state : ContractState) :
    (withExactInQuote rawAmountIn state).storage afterProductSlot =
      productAfterValue rawAmountIn := by
  simp [withExactInQuote, beforeProductSlot, afterProductSlot]

end Examples.BalancerReClamm
