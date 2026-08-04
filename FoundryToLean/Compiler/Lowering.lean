import FoundryToLean.Compiler.Types

namespace Compiler.FoundrySpec

open Verity.FoundrySpec

private def diagnostic (code : String) (source : SourceSpan)
    (reason remedy : String) : Diagnostic := {
  code
  stage := .lower
  source := some source
  reason
  remedy
}

private def canonicalStrings (values : List String) : List String :=
  values.mergeSort (· < ·) |>.eraseDups

private def exprType : SolidityExpr → SolidityType
  | .uintLiteral _ (some width) _ => .uint width
  | .uintLiteral _ none _ => .literalNumber
  | .boolLiteral _ _ => .bool
  | .getterCall _ _ _ returnType _ => returnType
  | .cast width _ _ => .uint width
  | .binary _ _ _ _ resultType _ => resultType
  | .unary _ _ resultType _ => resultType
  | .unsupported _ _ resultType _ => resultType

private def inferredUIntWidth? (expression : SolidityExpr) : Option UIntWidth :=
  match exprType expression with
  | .uint width => some width
  | _ => none

private def comparisonWidth? (lhs rhs : SolidityExpr) : Option UIntWidth :=
  match inferredUIntWidth? lhs with
  | some width => some width
  | none => inferredUIntWidth? rhs

private def findGetter? (bindings : List GetterBinding) (declarationId : Nat)
    (receiver : GetterReceiver) : Option GetterBinding :=
  match receiver with
  | .unsupported _ => none
  | .direct | .declaration _ =>
      let receiverDeclarationId := match receiver with
        | .direct => none
        | .declaration receiverId => some receiverId
        | .unsupported _ => none
      bindings.find? fun binding =>
        binding.declarationId == declarationId &&
          binding.receiverDeclarationId == receiverDeclarationId

private def typeName : SolidityType → String
  | .uint width => s!"uint{width.bits}"
  | .bool => "bool"
  | .literalNumber => "number literal"
  | .unsupported description => description

private def unsupportedDiagnostic (source : SourceSpan) (nodeType detail : String) : Diagnostic :=
  diagnostic "FS_LOWER_UNSUPPORTED_CONSTRUCT" source
    s!"Unsupported Solidity construct {nodeType}{if detail.isEmpty then "" else s!" ({detail})"}"
    "Rewrite the invariant using the documented FoundrySpec V1 scalar expression subset."

private def mismatchDiagnostic (source : SourceSpan) (expected actual : String) : Diagnostic :=
  diagnostic "FS_LOWER_TYPE_MISMATCH" source
    s!"Expected {expected}, got {actual}"
    "Use explicit unsigned casts and keep both operands at the same supported scalar type."

mutual
  private partial def lowerUInt (bindings : List GetterBinding) (width : UIntWidth)
      (expression : SolidityExpr) : Except Diagnostic (Expr (.uint width) × List String) := do
    match expression with
    | .uintLiteral value inferred source =>
        match inferred with
        | some actualWidth =>
            if actualWidth != width then
              throw <| mismatchDiagnostic source s!"uint{width.bits}" s!"uint{actualWidth.bits}"
        | none => pure ()
        if h : value < width.modulus then
          pure (.uint width ⟨value, h⟩, [])
        else
          throw <| diagnostic "FS_LOWER_LITERAL_RANGE" source
            s!"Literal {value} is outside uint{width.bits}"
            s!"Use a value smaller than 2^{width.bits}; solc rejects out-of-range narrow literals."
    | .getterCall declarationId receiverDeclarationId args returnType source =>
        if !args.isEmpty then
          throw <| unsupportedDiagnostic source "FunctionCall" "getter arguments"
        match findGetter? bindings declarationId receiverDeclarationId with
        | none =>
            throw <| diagnostic "FS_LOWER_GETTER_NOT_DISCOVERED" source
              s!"No selected getter is bound to declaration {declarationId}"
              "Select the referenced zero-argument view getter and include its ABI entry."
        | some getter =>
            match returnType, getter.returnType with
            | .uint actual, .uint bound =>
                if hActual : actual = width then
                  if bound = width then
                    let lowered : Expr (.uint width) := hActual ▸ Expr.uintGetter actual getter.runtimeKey
                    pure (lowered, [getter.runtimeKey])
                  else
                    throw <| mismatchDiagnostic source s!"uint{width.bits}" s!"uint{bound.bits}"
                else
                  throw <| mismatchDiagnostic source s!"uint{width.bits}" s!"uint{actual.bits}"
            | _, bound => throw <| mismatchDiagnostic source s!"uint{width.bits}" (typeName bound)
    | .cast target inner source =>
        if hTarget : target = width then
          let sourceWidth := (inferredUIntWidth? inner).getD .w256
          let (lowered, getters) ← lowerUInt bindings sourceWidth inner
          let casted : Expr (.uint width) := hTarget ▸ Expr.cast target lowered
          pure (casted, getters)
        else
          throw <| mismatchDiagnostic source s!"uint{width.bits}" s!"uint{target.bits}"
    | .binary operator mode lhs rhs resultType source =>
        match resultType with
        | .uint resultWidth =>
            if resultWidth = width then
              let (loweredLhs, lhsGetters) ← lowerUInt bindings width lhs
              let (loweredRhs, rhsGetters) ← lowerUInt bindings width rhs
              let getters := canonicalStrings (lhsGetters ++ rhsGetters)
              match operator with
              | .add => pure (.add mode width loweredLhs loweredRhs, getters)
              | .sub => pure (.sub mode width loweredLhs loweredRhs, getters)
              | .mul => pure (.mul mode width loweredLhs loweredRhs, getters)
              | .div => pure (.div width loweredLhs loweredRhs, getters)
              | .mod => pure (.mod width loweredLhs loweredRhs, getters)
              | .unsupported detail => throw <| unsupportedDiagnostic source "BinaryOperation" detail
              | _ => throw <| mismatchDiagnostic source s!"uint{width.bits}" "boolean expression"
            else
              throw <| mismatchDiagnostic source s!"uint{width.bits}" s!"uint{resultWidth.bits}"
        | actual => throw <| mismatchDiagnostic source s!"uint{width.bits}" (typeName actual)
    | .unsupported nodeType detail _ source =>
        throw <| unsupportedDiagnostic source nodeType detail
    | other => throw <| mismatchDiagnostic other.source s!"uint{width.bits}" (typeName (exprType other))

  private partial def lowerBool (bindings : List GetterBinding)
      (expression : SolidityExpr) : Except Diagnostic (Expr .bool × List String) := do
    match expression with
    | .boolLiteral value _ => pure (.bool value, [])
    | .getterCall declarationId receiverDeclarationId args returnType source =>
        if !args.isEmpty then
          throw <| unsupportedDiagnostic source "FunctionCall" "getter arguments"
        match findGetter? bindings declarationId receiverDeclarationId with
        | none =>
            throw <| diagnostic "FS_LOWER_GETTER_NOT_DISCOVERED" source
              s!"No selected getter is bound to declaration {declarationId}"
              "Select the referenced zero-argument view getter and include its ABI entry."
        | some getter =>
            match returnType, getter.returnType with
            | .bool, .bool => pure (.boolGetter getter.runtimeKey, [getter.runtimeKey])
            | _, bound => throw <| mismatchDiagnostic source "bool" (typeName bound)
    | .unary .not inner resultType source =>
        if resultType != .bool then
          throw <| mismatchDiagnostic source "bool" (typeName resultType)
        let (lowered, getters) ← lowerBool bindings inner
        pure (.not lowered, getters)
    | .unary (.unsupported detail) _ _ source =>
        throw <| unsupportedDiagnostic source "UnaryOperation" detail
    | .binary operator _ lhs rhs resultType source =>
        if resultType != .bool then
          throw <| mismatchDiagnostic source "bool" (typeName resultType)
        match operator with
        | .and =>
            let (loweredLhs, lhsGetters) ← lowerBool bindings lhs
            let (loweredRhs, rhsGetters) ← lowerBool bindings rhs
            pure (.and loweredLhs loweredRhs, canonicalStrings (lhsGetters ++ rhsGetters))
        | .or =>
            let (loweredLhs, lhsGetters) ← lowerBool bindings lhs
            let (loweredRhs, rhsGetters) ← lowerBool bindings rhs
            pure (.or loweredLhs loweredRhs, canonicalStrings (lhsGetters ++ rhsGetters))
        | .eq | .neq =>
            match exprType lhs, exprType rhs with
            | .bool, _ | _, .bool =>
                let (loweredLhs, lhsGetters) ← lowerBool bindings lhs
                let (loweredRhs, rhsGetters) ← lowerBool bindings rhs
                let equality := Expr.boolEq loweredLhs loweredRhs
                let result := if operator == .neq then Expr.not equality else equality
                pure (result, canonicalStrings (lhsGetters ++ rhsGetters))
            | _, _ =>
                match comparisonWidth? lhs rhs with
                | none =>
                    throw <| diagnostic "FS_LOWER_AMBIGUOUS_LITERAL" source
                      "Equality between two untyped numeric literals has no supported uint width"
                      "Cast one operand to uint8/16/32/64/128/256."
                | some width =>
                    let (loweredLhs, lhsGetters) ← lowerUInt bindings width lhs
                    let (loweredRhs, rhsGetters) ← lowerUInt bindings width rhs
                    let equality := Expr.uintEq loweredLhs loweredRhs
                    let result := if operator == .neq then Expr.not equality else equality
                    pure (result, canonicalStrings (lhsGetters ++ rhsGetters))
        | .lt | .le | .gt | .ge =>
            match comparisonWidth? lhs rhs with
            | none =>
                throw <| diagnostic "FS_LOWER_AMBIGUOUS_LITERAL" source
                  "Comparison has no statically known supported uint width"
                  "Use a supported uint getter or an explicit uint cast."
            | some width =>
                let (loweredLhs, lhsGetters) ← lowerUInt bindings width lhs
                let (loweredRhs, rhsGetters) ← lowerUInt bindings width rhs
                let lowered :=
                  match operator with
                  | .lt => Expr.lt loweredLhs loweredRhs
                  | .le => Expr.le loweredLhs loweredRhs
                  | .gt => Expr.lt loweredRhs loweredLhs
                  | .ge => Expr.le loweredRhs loweredLhs
                  | _ => Expr.bool false
                pure (lowered, canonicalStrings (lhsGetters ++ rhsGetters))
        | .unsupported detail => throw <| unsupportedDiagnostic source "BinaryOperation" detail
        | _ => throw <| mismatchDiagnostic source "bool" "unsigned arithmetic expression"
    | .unsupported nodeType detail _ source =>
        throw <| unsupportedDiagnostic source nodeType detail
    | other => throw <| mismatchDiagnostic other.source "bool" (typeName (exprType other))
end

def lowerExpression (bindings : List GetterBinding)
    (expression : SolidityExpr) : Except Diagnostic LoweredExpression := do
  match exprType expression with
  | .uint width =>
      let (lowered, getters) ← lowerUInt bindings width expression
      pure (.uint width lowered getters)
  | .bool =>
      let (lowered, getters) ← lowerBool bindings expression
      pure (.bool lowered getters)
  | .literalNumber =>
      throw <| diagnostic "FS_LOWER_AMBIGUOUS_LITERAL" expression.source
        "A top-level numeric literal has no supported uint width"
        "Cast the literal to uint8/16/32/64/128/256."
  | .unsupported description => throw <| unsupportedDiagnostic expression.source "Type" description

private def lowerBoundary (bindings : List GetterBinding)
    (boundary : SolidityBoundary) : Except Diagnostic (Boundary × List String) := do
  match ← lowerExpression bindings boundary.condition with
  | .uint width _ _ =>
      throw <| mismatchDiagnostic boundary.source "bool" s!"uint{width.bits}"
  | .bool condition getters =>
      let lowered :=
        match boundary.kind with
        | .assert => Boundary.assert condition boundary.message
        | .require => Boundary.require condition boundary.message
        | .assume => Boundary.assume condition boundary.message
        | .returnValue => Boundary.observe condition boundary.message
      pure (lowered, getters)

def lowerInvariant (bindings : List GetterBinding) (actions : List String)
    (failOnRevert : Bool) (invariant : SolidityInvariant) :
    Except (List Diagnostic) FoundrySpecIR :=
  if invariant.boundaries.isEmpty then
    .error [diagnostic "FS_LOWER_EMPTY_INVARIANT" invariant.source
      s!"Invariant {invariant.name} contains no supported assertion boundary"
      "Add assert, require, vm.assume, or a supported boolean return expression."]
  else
    let outcomes := invariant.boundaries.map (lowerBoundary bindings)
    let diagnostics := outcomes.filterMap fun
      | .error diagnostic => some diagnostic
      | .ok _ => none
    if diagnostics.isEmpty then
      let lowered := outcomes.filterMap fun
        | .ok value => some value
        | .error _ => none
      .ok {
        version := currentVersion
        source := invariant.source
        invariantName := invariant.name
        checks := lowered.map Prod.fst
        selectedGetterSignatures := canonicalStrings (lowered.flatMap Prod.snd)
        selectedHandlerSignatures := canonicalStrings actions
        failOnRevert
      }
    else
      .error (sortDiagnostics diagnostics)

def lowerInvariants (bindings : List GetterBinding) (actions : List String)
    (failOnRevert : Bool) (invariants : List SolidityInvariant) : LoweringReport :=
  let outcomes := invariants.map (lowerInvariant bindings actions failOnRevert)
  let specs := outcomes.filterMap fun
    | .ok spec => some spec
    | .error _ => none
  let diagnostics := outcomes.flatMap fun
    | .ok _ => []
    | .error errors => errors
  {
    specs := specs.mergeSort fun lhs rhs => lhs.invariantName < rhs.invariantName
    diagnostics := sortDiagnostics diagnostics
  }

end Compiler.FoundrySpec
