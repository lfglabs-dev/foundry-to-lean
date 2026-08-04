import FoundryToLean.Compiler.Types

namespace Compiler.FoundrySpec

open Verity
open Verity.FoundrySpec

structure GeneratedArtifact where
  relativePath : System.FilePath
  content : String
  deriving Repr

private def leanString (value : String) : String := reprStr value

private def renderWidth : UIntWidth → String
  | .w8 => ".w8"
  | .w16 => ".w16"
  | .w32 => ".w32"
  | .w64 => ".w64"
  | .w128 => ".w128"
  | .w256 => ".w256"

private def renderMode : ArithmeticMode → String
  | .checked => ".checked"
  | .wrapping => ".wrapping"

private def renderExpr : {type : Verity.FoundrySpec.IRType} →
    Verity.FoundrySpec.Expr type → String
  | _, .uint width literal =>
      s!"(.uint {renderWidth width} ⟨{literal.val}, by decide⟩)"
  | _, .bool value => s!"(.bool {if value then "true" else "false"})"
  | _, .uintGetter width signature =>
      s!"(.uintGetter {renderWidth width} {leanString signature})"
  | _, .boolGetter signature => s!"(.boolGetter {leanString signature})"
  | _, .cast target expression =>
      s!"(.cast {renderWidth target} {renderExpr expression})"
  | _, .add mode width lhs rhs =>
      s!"(.add {renderMode mode} {renderWidth width} {renderExpr lhs} {renderExpr rhs})"
  | _, .sub mode width lhs rhs =>
      s!"(.sub {renderMode mode} {renderWidth width} {renderExpr lhs} {renderExpr rhs})"
  | _, .mul mode width lhs rhs =>
      s!"(.mul {renderMode mode} {renderWidth width} {renderExpr lhs} {renderExpr rhs})"
  | _, .div width lhs rhs =>
      s!"(.div {renderWidth width} {renderExpr lhs} {renderExpr rhs})"
  | _, .mod width lhs rhs =>
      s!"(.mod {renderWidth width} {renderExpr lhs} {renderExpr rhs})"
  | _, .uintEq lhs rhs => s!"(.uintEq {renderExpr lhs} {renderExpr rhs})"
  | _, .boolEq lhs rhs => s!"(.boolEq {renderExpr lhs} {renderExpr rhs})"
  | _, .lt lhs rhs => s!"(.lt {renderExpr lhs} {renderExpr rhs})"
  | _, .le lhs rhs => s!"(.le {renderExpr lhs} {renderExpr rhs})"
  | _, .and lhs rhs => s!"(.and {renderExpr lhs} {renderExpr rhs})"
  | _, .or lhs rhs => s!"(.or {renderExpr lhs} {renderExpr rhs})"
  | _, .not expression => s!"(.not {renderExpr expression})"

private def renderBoundary : Boundary → String
  | .assert expression message =>
      s!".assert {renderExpr expression} {leanString message}"
  | .require expression message =>
      s!".require {renderExpr expression} {leanString message}"
  | .assume expression message =>
      s!".assume {renderExpr expression} {leanString message}"
  | .observe expression message =>
      s!".observe {renderExpr expression} {leanString message}"

private def renderList (items : List String) : String :=
  "[" ++ String.intercalate ", " items ++ "]"

private def renderSource (source : SourceSpan) : String :=
  "{ path := " ++ leanString source.path ++
    ", startLine := " ++ toString source.startLine ++
    ", startColumn := " ++ toString source.startColumn ++
    ", endLine := " ++ toString source.endLine ++
    ", endColumn := " ++ toString source.endColumn ++ " }"

private def renderSpec (spec : FoundrySpecIR) : String :=
  "{\n    version := .v1\n" ++
  "    source := " ++ renderSource spec.source ++ "\n" ++
  "    invariantName := " ++ leanString spec.invariantName ++ "\n" ++
  "    checks := " ++ renderList (spec.checks.map renderBoundary) ++ "\n" ++
  "    selectedGetterSignatures := " ++
    renderList (spec.selectedGetterSignatures.map leanString) ++ "\n" ++
  "    selectedHandlerSignatures := " ++
    renderList (spec.selectedHandlerSignatures.map leanString) ++ "\n" ++
  "    failOnRevert := " ++ (if spec.failOnRevert then "true" else "false") ++ " }"

private def renderIdentifierChar (char : Char) : String :=
  if char.isAlphanum then String.singleton char
  else s!"_x{char.toNat}_"

/-- Solidity names are encoded injectively as Lean identifiers. -/
def generatedIdentifier (name : String) : String :=
  String.join (name.toList.map renderIdentifierChar)

private def renderInvariant (owner : String) (spec : FoundrySpecIR) : String :=
  let name := generatedIdentifier spec.invariantName
  s!"def {name}Spec : FoundrySpecIR := {renderSpec spec}\n\n" ++
  s!"def {name}Invariant (state : ContractState) : Prop :=\n" ++
  s!"  invariantHolds {owner}.foundryModel {name}Spec state\n\n" ++
  s!"def {name}InitialObligation : Prop :=\n" ++
  s!"  {name}Invariant {owner}.foundryInitial\n\n" ++
  s!"def {name}PreservationObligation : Prop :=\n" ++
  s!"  ∀ handler ∈ {owner}.foundryHandlers, ∀ args, ∀ hArity : args.length = handler.parameterCount,\n" ++
  s!"    PreservationObligation {name}Invariant handlerTraceModel\n" ++
  s!"      ⟨handler, args, hArity⟩\n\n" ++
  s!"def {name}NonReversionObligation : Prop :=\n" ++
  s!"  ∀ handler ∈ {owner}.foundryHandlers, ∀ args, ∀ hArity : args.length = handler.parameterCount,\n" ++
  s!"    NonReversionObligation handlerTraceModel ⟨handler, args, hArity⟩\n\n" ++
  s!"def {name}ReversionPreservationObligation : Prop :=\n" ++
  s!"  ∀ handler ∈ {owner}.foundryHandlers, ∀ args, ∀ hArity : args.length = handler.parameterCount,\n" ++
  s!"    ReversionPreservationObligation handlerTraceModel ⟨handler, args, hArity⟩\n\n" ++
  s!"theorem {name}ReversionPreservation : {name}ReversionPreservationObligation := by\n" ++
  "  intro handler _ args hArity\n" ++
  "  exact ContractTraceModel.ofContract_reversionPreservation\n" ++
  "    (fun call : ActionCall => call.handler.run call.args) ⟨handler, args, hArity⟩\n"

/-- Render the generated definitions/obligations artifact. User proofs import it
from a separate file which this emitter never creates or overwrites. -/
def renderGeneratedLean (modelModule ownerNamespace : Lean.Name)
    (specs : List FoundrySpecIR) : GeneratedArtifact :=
  let owner := Lean.Name.toString ownerNamespace
  let modelModuleText := Lean.Name.toString modelModule
  let body := String.intercalate "\n" <|
    (specs.mergeSort fun lhs rhs => lhs.invariantName < rhs.invariantName).map
      (renderInvariant owner)
  {
    relativePath := "FoundryGenerated.lean"
    content :=
      "/- GENERATED BY verity-foundry. DO NOT EDIT.\n" ++
      "USER-OWNED PROOF FILES ARE NEVER MODIFIED. -/\n" ++
      s!"import {modelModuleText}\n" ++
      "import FoundryToLean.Semantics\n\n" ++
      s!"namespace {owner}.FoundryGenerated\n\n" ++
      "open Verity Verity.FoundrySpec\n\n" ++
      body ++ "\n\n" ++
      s!"end {owner}.FoundryGenerated\n"
  }

end Compiler.FoundrySpec
