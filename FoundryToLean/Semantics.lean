import Verity.Core

/-!
# Foundry invariant specification semantics

This module is the compiler-independent target for Foundry-style invariant
imports. V1 deliberately supports only the following Solidity fragment:

* `bool` and unsigned integer literals;
* zero-argument read-only `bool` and unsigned integer getter calls, including
  getter reverts; parameterized view calls are outside V1;
* unsigned casts to `uint8`, `uint16`, `uint32`, `uint64`, `uint128`, and
  `uint256`;
* checked or wrapping `+`, `-`, and `*`, plus Solidity `/` and `%` (both revert
  on zero even in an `unchecked` block);
* unsigned `<`/`<=`, typed equality, short-circuit `&&`/`||`, and `!`;
* `assert`, `require`, and `assume` boundaries.

Signed integers, addresses, bytes, bitwise operators, exponentiation, ternaries,
and state-mutating expression calls are outside V1. Frontends must reject them.

The trace layer is parameterized by call and return types. It consumes explicit
`ContractResult` values, retains successful return values and revert payloads,
and makes rollback a proof obligation rather than silently assuming it.
-/

namespace Verity.FoundrySpec

open Verity

/-! ## Versioned, typed IR -/

/-- Schema versions are explicit tags, not open-ended natural numbers. -/
inductive Version where
  | v1
  deriving Repr, DecidableEq, BEq

def currentVersion : Version := .v1

/-- Source location retained in diagnostics and generated artifact metadata. -/
structure SourceSpan where
  path : String
  startLine : Nat
  startColumn : Nat
  endLine : Nat
  endColumn : Nat
  deriving Repr, DecidableEq

/-- The unsigned widths admitted by FoundrySpecIR V1. -/
inductive UIntWidth where
  | w8
  | w16
  | w32
  | w64
  | w128
  | w256
  deriving Repr, DecidableEq, BEq

@[simp] theorem UIntWidth.beq_self (width : UIntWidth) : (width == width) = true := by
  cases width <;> rfl

def UIntWidth.bits : UIntWidth → Nat
  | .w8 => 8
  | .w16 => 16
  | .w32 => 32
  | .w64 => 64
  | .w128 => 128
  | .w256 => 256

def UIntWidth.modulus (width : UIntWidth) : Nat :=
  2 ^ width.bits

/-- Truncation/zero-extension semantics for unsigned Solidity casts. -/
def UIntWidth.normalize (width : UIntWidth) (value : Uint256) : Uint256 :=
  Verity.Core.Uint256.ofNat (value.val % width.modulus)

/-- A source literal whose value is statically known to fit its unsigned width.
Out-of-range narrow literals cannot be represented; explicit narrowing must use
`Expr.cast`. -/
abbrev UIntLiteral (width : UIntWidth) := Fin width.modulus

/-- A read-only call has no state result, but can still revert. -/
inductive ViewResult (α : Type) where
  | value : α → ViewResult α
  | revert : String → ViewResult α
  deriving Repr, DecidableEq

/-- A V1 zero-argument unsigned view getter. Parameterized view calls are
outside the V1 expression subset. -/
structure UIntGetter where
  abiSignature : String
  width : UIntWidth
  read : ContractState → ViewResult Uint256

/-- A V1 zero-argument boolean view getter. -/
structure BoolGetter where
  abiSignature : String
  read : ContractState → ViewResult Bool

/-- Model boundary supplied by the consumer Lean project. -/
structure Model where
  uintGetters : List UIntGetter
  boolGetters : List BoolGetter

def findUIntGetter? (model : Model) (width : UIntWidth)
    (signature : String) : Option UIntGetter :=
  model.uintGetters.find? fun getter =>
    getter.width == width && getter.abiSignature == signature

def findBoolGetter? (model : Model) (signature : String) : Option BoolGetter :=
  model.boolGetters.find? fun getter => getter.abiSignature == signature

/-- Solidity 0.8 arithmetic is checked unless the typed AST marks an unchecked
context. Division and modulo by zero revert in both modes. -/
inductive ArithmeticMode where
  | checked
  | wrapping
  deriving Repr, DecidableEq, BEq

/-- Static types in the V1 expression language. Unsigned width is part of the
type so arithmetic cannot accidentally mix, for example, `uint8` and `uint256`. -/
inductive IRType where
  | uint : UIntWidth → IRType
  | bool : IRType
  deriving Repr, DecidableEq, BEq

def IRType.denote : IRType → Type
  | .uint _ => Uint256
  | .bool => Bool

/-- Typed V1 expression AST. Ill-typed expressions such as adding booleans,
mixing integer widths without a cast, or asserting an integer are
unrepresentable. -/
inductive Expr : IRType → Type where
  | uint (width : UIntWidth) : UIntLiteral width → Expr (.uint width)
  | bool : Bool → Expr .bool
  | uintGetter (width : UIntWidth) : String → Expr (.uint width)
  | boolGetter : String → Expr .bool
  | cast (target : UIntWidth) {source : UIntWidth} :
      Expr (.uint source) → Expr (.uint target)
  | add (mode : ArithmeticMode) (width : UIntWidth) :
      Expr (.uint width) → Expr (.uint width) → Expr (.uint width)
  | sub (mode : ArithmeticMode) (width : UIntWidth) :
      Expr (.uint width) → Expr (.uint width) → Expr (.uint width)
  | mul (mode : ArithmeticMode) (width : UIntWidth) :
      Expr (.uint width) → Expr (.uint width) → Expr (.uint width)
  | div (width : UIntWidth) :
      Expr (.uint width) → Expr (.uint width) → Expr (.uint width)
  | mod (width : UIntWidth) :
      Expr (.uint width) → Expr (.uint width) → Expr (.uint width)
  | uintEq {width : UIntWidth} : Expr (.uint width) → Expr (.uint width) → Expr .bool
  | boolEq : Expr .bool → Expr .bool → Expr .bool
  | lt {width : UIntWidth} : Expr (.uint width) → Expr (.uint width) → Expr .bool
  | le {width : UIntWidth} : Expr (.uint width) → Expr (.uint width) → Expr .bool
  | and : Expr .bool → Expr .bool → Expr .bool
  | or : Expr .bool → Expr .bool → Expr .bool
  | not : Expr .bool → Expr .bool
  deriving Repr

/-- Boundaries have typed boolean conditions and retain their source message. -/
inductive Boundary where
  | assert : Expr .bool → String → Boundary
  | require : Expr .bool → String → Boundary
  | assume : Expr .bool → String → Boundary
  /-- Forge ignores invariant return data, but evaluating the return expression
  can still revert through a view call. -/
  | observe : Expr .bool → String → Boundary
  deriving Repr

/-- Typed, versioned, source-independent representation emitted by a decoder. -/
structure FoundrySpecIR where
  version : Version
  source : SourceSpan
  invariantName : String
  checks : List Boundary
  selectedGetterSignatures : List String
  selectedHandlerSignatures : List String
  /-- V1 accepts only Forge configurations where handler reverts fail a run. -/
  failOnRevert : Bool
  deriving Repr

def FoundrySpecIR.valid (spec : FoundrySpecIR) : Prop :=
  spec.version = currentVersion ∧ spec.failOnRevert = true

/-! ## Expression and assertion semantics -/

/-- Runtime failures remain distinct all the way to generated obligations. -/
inductive SpecFailure where
  | callRevert : String → SpecFailure
  | assertFail : String → SpecFailure
  | assumeFail : String → SpecFailure
  deriving Repr, DecidableEq

inductive EvalResult (α : Type) where
  | value : α → EvalResult α
  | failure : SpecFailure → EvalResult α
  deriving Repr, DecidableEq

namespace EvalResult

def bind (result : EvalResult α) (next : α → EvalResult β) : EvalResult β :=
  match result with
  | EvalResult.value payload => next payload
  | EvalResult.failure error => .failure error

end EvalResult

def arithmeticRevert (width : UIntWidth) (operation reason : String) :
    EvalResult Uint256 :=
  .failure (.callRevert s!"uint{width.bits} {operation} {reason}")

def evalAdd (mode : ArithmeticMode) (width : UIntWidth)
    (lhs rhs : Uint256) : EvalResult Uint256 :=
  let lhs := width.normalize lhs
  let rhs := width.normalize rhs
  let raw := lhs.val + rhs.val
  match mode with
  | .checked =>
      if raw < width.modulus then .value (Verity.Core.Uint256.ofNat raw)
      else arithmeticRevert width "addition" "overflow"
  | .wrapping => .value (Verity.Core.Uint256.ofNat (raw % width.modulus))

def evalSub (mode : ArithmeticMode) (width : UIntWidth)
    (lhs rhs : Uint256) : EvalResult Uint256 :=
  let lhs := width.normalize lhs
  let rhs := width.normalize rhs
  match mode with
  | .checked =>
      if rhs.val ≤ lhs.val then .value (Verity.Core.Uint256.ofNat (lhs.val - rhs.val))
      else arithmeticRevert width "subtraction" "underflow"
  | .wrapping =>
      .value (Verity.Core.Uint256.ofNat ((lhs.val + width.modulus - rhs.val) % width.modulus))

def evalMul (mode : ArithmeticMode) (width : UIntWidth)
    (lhs rhs : Uint256) : EvalResult Uint256 :=
  let lhs := width.normalize lhs
  let rhs := width.normalize rhs
  let raw := lhs.val * rhs.val
  match mode with
  | .checked =>
      if raw < width.modulus then .value (Verity.Core.Uint256.ofNat raw)
      else arithmeticRevert width "multiplication" "overflow"
  | .wrapping => .value (Verity.Core.Uint256.ofNat (raw % width.modulus))

def evalDiv (width : UIntWidth) (lhs rhs : Uint256) : EvalResult Uint256 :=
  let lhs := width.normalize lhs
  let rhs := width.normalize rhs
  if rhs.val = 0 then arithmeticRevert width "division" "by zero"
  else .value (Verity.Core.Uint256.ofNat (lhs.val / rhs.val))

def evalMod (width : UIntWidth) (lhs rhs : Uint256) : EvalResult Uint256 :=
  let lhs := width.normalize lhs
  let rhs := width.normalize rhs
  if rhs.val = 0 then arithmeticRevert width "modulo" "by zero"
  else .value (Verity.Core.Uint256.ofNat (lhs.val % rhs.val))

def evalUintEq (lhs rhs : Uint256) : EvalResult Bool :=
  .value (lhs == rhs)

def evalBoolEq (lhs rhs : Bool) : EvalResult Bool :=
  .value (lhs == rhs)

def evalLt (lhs rhs : Uint256) : EvalResult Bool :=
  .value (decide (lhs < rhs))

def evalLe (lhs rhs : Uint256) : EvalResult Bool :=
  .value (decide (lhs ≤ rhs))

/-- Public evaluator for the typed expression fragment. -/
def evalExpr (model : Model) (state : ContractState) {ty : IRType}
    (expression : Expr ty) : EvalResult ty.denote :=
  match expression with
  | .uint _ value => .value (Verity.Core.Uint256.ofNat value.val)
  | .bool value => .value value
  | .uintGetter width signature =>
      match findUIntGetter? model width signature with
      | none => .failure (.callRevert s!"unlinked view getter {signature}")
      | some getter =>
          match getter.read state with
          | .value value => .value (width.normalize value)
          | .revert reason => .failure (.callRevert s!"{signature}: {reason}")
  | .boolGetter signature =>
      match findBoolGetter? model signature with
      | none => .failure (.callRevert s!"unlinked view getter {signature}")
      | some getter =>
          match getter.read state with
          | .value value => .value value
          | .revert reason => .failure (.callRevert s!"{signature}: {reason}")
  | .cast width value =>
      (evalExpr model state value).bind fun result => .value (width.normalize result)
  | .add mode width lhs rhs =>
      (evalExpr model state lhs).bind fun lhsValue =>
        (evalExpr model state rhs).bind fun rhsValue => evalAdd mode width lhsValue rhsValue
  | .sub mode width lhs rhs =>
      (evalExpr model state lhs).bind fun lhsValue =>
        (evalExpr model state rhs).bind fun rhsValue => evalSub mode width lhsValue rhsValue
  | .mul mode width lhs rhs =>
      (evalExpr model state lhs).bind fun lhsValue =>
        (evalExpr model state rhs).bind fun rhsValue => evalMul mode width lhsValue rhsValue
  | .div width lhs rhs =>
      (evalExpr model state lhs).bind fun lhsValue =>
        (evalExpr model state rhs).bind fun rhsValue => evalDiv width lhsValue rhsValue
  | .mod width lhs rhs =>
      (evalExpr model state lhs).bind fun lhsValue =>
        (evalExpr model state rhs).bind fun rhsValue => evalMod width lhsValue rhsValue
  | .uintEq lhs rhs =>
      (evalExpr model state lhs).bind fun lhsValue =>
        (evalExpr model state rhs).bind fun rhsValue => evalUintEq lhsValue rhsValue
  | .boolEq lhs rhs =>
      (evalExpr model state lhs).bind fun lhsValue =>
        (evalExpr model state rhs).bind fun rhsValue => evalBoolEq lhsValue rhsValue
  | .lt lhs rhs =>
      (evalExpr model state lhs).bind fun lhsValue =>
        (evalExpr model state rhs).bind fun rhsValue => evalLt lhsValue rhsValue
  | .le lhs rhs =>
      (evalExpr model state lhs).bind fun lhsValue =>
        (evalExpr model state rhs).bind fun rhsValue => evalLe lhsValue rhsValue
  | .and lhs rhs =>
      match evalExpr model state lhs with
      | .failure failure => .failure failure
      | .value false => .value false
      | .value true => evalExpr model state rhs
  | .or lhs rhs =>
      match evalExpr model state lhs with
      | .failure failure => .failure failure
      | .value true => .value true
      | .value false => evalExpr model state rhs
  | .not value =>
      (evalExpr model state value).bind fun result => .value (!result)

def evalBoundary (model : Model) (state : ContractState) : Boundary → EvalResult Unit
  | .assert condition message =>
      match evalExpr model state condition with
      | .failure failure => .failure failure
      | .value true => .value ()
      | .value false => .failure (.assertFail message)
  | .require condition message =>
      match evalExpr model state condition with
      | .failure failure => .failure failure
      | .value true => .value ()
      | .value false => .failure (.callRevert message)
  | .assume condition message =>
      match evalExpr model state condition with
      | .failure failure => .failure failure
      | .value true => .value ()
      | .value false => .failure (.assumeFail message)
  | .observe expression _ =>
      match evalExpr model state expression with
      | .failure failure => .failure failure
      | .value _ => .value ()

def evalChecks (model : Model) (state : ContractState) : List Boundary → EvalResult Unit
  | [] => .value ()
  | check :: rest =>
      (evalBoundary model state check).bind fun _ => evalChecks model state rest

/-- Assumption failure discards a path rather than violating the invariant.
Assertion failure always violates it; call reverts follow the explicit policy. -/
def resultSatisfies (failOnRevert : Bool) : EvalResult Unit → Prop
  | .value _ => True
  | .failure (.assumeFail _) => True
  | .failure (.assertFail _) => False
  | .failure (.callRevert _) => failOnRevert = false

def invariantHolds (model : Model) (spec : FoundrySpecIR) (state : ContractState) : Prop :=
  spec.valid ∧ resultSatisfies spec.failOnRevert (evalChecks model state spec.checks)

/-! ## Parameterized ContractResult trace semantics -/

/-- A trace model is generic in both calls and successful return values. -/
structure ContractTraceModel (Call Return : Type) where
  step : Call → ContractState → ContractResult Return

/-- An entry retains the pre-state and full success-value/revert result. -/
structure TraceEntry (Call Return : Type) where
  call : Call
  preState : ContractState
  result : ContractResult Return

def TraceEntry.postState (entry : TraceEntry Call Return) : ContractState :=
  entry.result.getState

@[simp] theorem TraceEntry.postState_success (call : Call) (pre post : ContractState)
    (value : Return) :
    (TraceEntry.mk call pre (ContractResult.success value post)).postState = post := rfl

@[simp] theorem TraceEntry.postState_revert (call : Call) (pre rollback : ContractState)
    (message : String) :
    (TraceEntry.mk call pre (ContractResult.revert message rollback : ContractResult Return)).postState =
      rollback := rfl

/-- Execute a finite trace without normalizing raw results. Rollback is therefore
an explicit semantic obligation on the supplied model. -/
def runTrace (semantics : ContractTraceModel Call Return) (state : ContractState) :
    List Call → List (TraceEntry Call Return)
  | [] => []
  | call :: rest =>
      let result := semantics.step call state
      { call := call, preState := state, result := result } ::
        runTrace semantics result.getState rest

/-- States observed by a trace, including the initial state and every post-state. -/
def traceStates (semantics : ContractTraceModel Call Return) (state : ContractState) :
    List Call → List ContractState
  | [] => [state]
  | call :: rest =>
      state :: traceStates semantics (semantics.step call state).getState rest

def TraceInvariant (Inv : ContractState → Prop) (semantics : ContractTraceModel Call Return)
    (initial : ContractState) (calls : List Call) : Prop :=
  ∀ observed ∈ traceStates semantics initial calls, Inv observed

def TraceNonReverting (semantics : ContractTraceModel Call Return)
    (initial : ContractState) : List Call → Prop
  | [] => True
  | call :: rest =>
      (∃ value post, semantics.step call initial = ContractResult.success value post) ∧
        TraceNonReverting semantics (semantics.step call initial).getState rest

/-! ## First-class obligations -/

/-- Successful calls preserve the invariant. Reverts are handled separately. -/
def PreservationObligation (Inv : ContractState → Prop)
    (semantics : ContractTraceModel Call Return) (call : Call) : Prop :=
  ∀ pre value post, Inv pre →
    semantics.step call pre = ContractResult.success value post → Inv post

/-- The selected call succeeds for every state admitted by the model. -/
def NonReversionObligation (semantics : ContractTraceModel Call Return) (call : Call) : Prop :=
  ∀ pre, ∃ value post, semantics.step call pre = ContractResult.success value post

/-- Every raw revert carries the exact pre-call state. -/
def ReversionPreservationObligation (semantics : ContractTraceModel Call Return)
    (call : Call) : Prop :=
  ∀ pre message rollback,
    semantics.step call pre = ContractResult.revert message rollback → rollback = pre

/-! ## Generic finite-trace theorems -/

/-- Any finite trace preserves `Inv` from per-call success preservation and
rollback obligations. The theorem is generic in calls, return values, and the
invariant, so every Foundry-style invariant can reuse it. -/
theorem finiteTrace_invariant
    (semantics : ContractTraceModel Call Return) (Inv : ContractState → Prop)
    (initial : ContractState) (calls : List Call)
    (hInitial : Inv initial)
    (hPreserves : ∀ call ∈ calls, PreservationObligation Inv semantics call)
    (hReversions : ∀ call ∈ calls, ReversionPreservationObligation semantics call) :
    TraceInvariant Inv semantics initial calls := by
  induction calls generalizing initial with
  | nil =>
      intro observed hObserved
      simp [traceStates] at hObserved
      simpa [hObserved] using hInitial
  | cons call rest ih =>
      intro observed hObserved
      simp only [traceStates, List.mem_cons] at hObserved
      rcases hObserved with hHead | hTail
      · simpa [hHead] using hInitial
      · have hCallPreserves : PreservationObligation Inv semantics call := by
          exact hPreserves call (by simp)
        have hCallReversion : ReversionPreservationObligation semantics call := by
          exact hReversions call (by simp)
        have hNext : Inv (semantics.step call initial).getState := by
          cases hResult : semantics.step call initial with
          | success value post =>
              exact hCallPreserves initial value post hInitial hResult
          | revert message rollback =>
              have hRollback := hCallReversion initial message rollback hResult
              simpa [ContractResult.getState, hRollback] using hInitial
        have hRestPreserves :
            ∀ next ∈ rest, PreservationObligation Inv semantics next := by
          intro next hMember
          exact hPreserves next (by simp [hMember])
        have hRestReversions :
            ∀ next ∈ rest, ReversionPreservationObligation semantics next := by
          intro next hMember
          exact hReversions next (by simp [hMember])
        exact ih (semantics.step call initial).getState hNext hRestPreserves hRestReversions
          observed hTail

theorem finiteTrace_nonReverting
    (semantics : ContractTraceModel Call Return) (initial : ContractState) (calls : List Call)
    (hNonReverting : ∀ call ∈ calls, NonReversionObligation semantics call) :
    TraceNonReverting semantics initial calls := by
  induction calls generalizing initial with
  | nil => trivial
  | cons call rest ih =>
      constructor
      · exact hNonReverting call (by simp) initial
      · apply ih
        intro next hMember
        exact hNonReverting next (by simp [hMember])

/-- Strong fail-on-revert form: all observed states satisfy `Inv`, and every
call in the finite trace succeeds with a retained return value. -/
theorem finiteTrace_sound
    (semantics : ContractTraceModel Call Return) (Inv : ContractState → Prop)
    (initial : ContractState) (calls : List Call)
    (hInitial : Inv initial)
    (hPreserves : ∀ call ∈ calls, PreservationObligation Inv semantics call)
    (hReversions : ∀ call ∈ calls, ReversionPreservationObligation semantics call)
    (hNonReverting : ∀ call ∈ calls, NonReversionObligation semantics call) :
    TraceInvariant Inv semantics initial calls ∧ TraceNonReverting semantics initial calls :=
  ⟨finiteTrace_invariant semantics Inv initial calls hInitial hPreserves hReversions,
    finiteTrace_nonReverting semantics initial calls hNonReverting⟩

/-! ## EDSL handler adapter -/

/-- Adapt existing state-monad handlers while preserving `Contract.run` rollback
semantics at the trace boundary. -/
def ContractTraceModel.ofContract (handler : Call → Contract Return) :
    ContractTraceModel Call Return where
  step := fun call state => (handler call).run state

/-- `Contract.run` normalizes every revert to the pre-call snapshot, discharging
the generic trace model's explicit rollback obligation. -/
theorem ContractTraceModel.ofContract_reversionPreservation
    (handler : Call → Contract Return) (call : Call) :
    ReversionPreservationObligation (ContractTraceModel.ofContract handler) call := by
  intro pre message rollback hResult
  change (handler call).run pre = ContractResult.revert message rollback at hResult
  unfold Contract.run at hResult
  cases hRaw : handler call pre with
  | success value post => simp [hRaw] at hResult
  | revert rawMessage rawState =>
      simp [hRaw] at hResult
      exact hResult.2.symm

structure Handler where
  abiSignature : String
  parameterCount : Nat
  run : List Uint256 → Contract Unit

abbrev Handlers := List Handler

/-- A selected action call carries the ABI arity proof that Forge's fuzzer
provides when constructing calldata for that handler. -/
structure ActionCall where
  handler : Handler
  args : List Uint256
  arity : args.length = handler.parameterCount

def handlerTraceModel : ContractTraceModel ActionCall Unit where
  step := (ContractTraceModel.ofContract fun call => call.handler.run call.args).step

def actionPost (handler : Handler) (args : List Uint256) (state : ContractState) : ContractState :=
  (handler.run args).run state |>.getState

end Verity.FoundrySpec