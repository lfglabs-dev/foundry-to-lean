import Compiler.Json
import FoundryToLean.Compiler.Types

namespace Compiler.FoundrySpec

open Compiler.Json
open Verity.FoundrySpec

private def sourceJson (source : SourceSpan) : String :=
  jsonObject [
    ("path", jsonString source.path),
    ("startLine", toString source.startLine),
    ("startColumn", toString source.startColumn),
    ("endLine", toString source.endLine),
    ("endColumn", toString source.endColumn)
  ]

private def diagnosticJson (diagnostic : Diagnostic) : String :=
  jsonObject [
    ("code", jsonString diagnostic.code),
    ("stage", jsonString diagnostic.stage.label),
    ("source", diagnostic.source.map sourceJson |>.getD "null"),
    ("reason", jsonString diagnostic.reason),
    ("remedy", jsonString diagnostic.remedy)
  ]

/-- Stable machine-readable diagnostics, sorted independently of traversal order. -/
def renderDiagnosticsJson (diagnostics : List Diagnostic) : String :=
  jsonArray (sortDiagnostics diagnostics |>.map diagnosticJson)

private def linkageKey (result : LinkageResult) : String :=
  result.role.label ++ "\u0000" ++ result.receiverIdentity ++ "\u0000" ++ result.soliditySignature

private def linkageJson (result : LinkageResult) : String :=
  jsonObject [
    ("role", jsonString result.role.label),
    ("receiverIdentity", jsonString result.receiverIdentity),
    ("soliditySignature", jsonString result.soliditySignature),
    ("soliditySelector", toString result.soliditySelector),
    ("solidityInputs", jsonArray (result.solidityInputs.map jsonString)),
    ("solidityOutputs", jsonArray (result.solidityOutputs.map jsonString)),
    ("solidityStateMutability", jsonString result.solidityStateMutability),
    ("modelSignature", result.modelSignature.map jsonString |>.getD "null"),
    ("modelSelector", result.modelSelector.map toString |>.getD "null"),
    ("modelStateMutability", result.modelStateMutability.map jsonString |>.getD "null"),
    ("matched", if result.matched then "true" else "false"),
    ("diagnosticCode", result.diagnosticCode.map jsonString |>.getD "null")
  ]

private def invariantKey (invariant : InvariantPlan) : String :=
  invariant.name ++ "\u0000" ++ invariant.source.path ++ "\u0000" ++
    toString invariant.source.startLine ++ "\u0000" ++ toString invariant.source.startColumn

private def canonicalStrings (values : List String) : List String :=
  values.mergeSort (· < ·) |>.eraseDups

private def invariantJson (invariant : InvariantPlan) : String :=
  jsonObject [
    ("name", jsonString invariant.name),
    ("source", sourceJson invariant.source),
    ("lowered", if invariant.spec.isSome then "true" else "false"),
    ("getters", jsonArray (canonicalStrings invariant.getterSignatures |>.map jsonString)),
    ("actions", jsonArray (canonicalStrings invariant.actionSignatures |>.map jsonString)),
    ("linkage", jsonArray (invariant.linkage.mergeSort
      (fun lhs rhs => linkageKey lhs < linkageKey rhs) |>.map linkageJson))
  ]

/-- Deterministic full import plan with a linkage result for every selected item
of every invariant.  Sorting is part of the serialization contract. -/
def renderImportPlanJson (plan : ImportPlan) : String :=
  jsonObject [
    ("schemaVersion", toString plan.schemaVersion),
    ("toolchain", jsonObject [
      ("solc", jsonString plan.solcVersion),
      ("forge", jsonString plan.forgeVersion)
    ]),
    ("effectiveConfig", plan.effectiveInvariantConfig.compress),
    ("invariants", jsonArray (plan.invariants.mergeSort
      (fun lhs rhs => invariantKey lhs < invariantKey rhs) |>.map invariantJson)),
    ("diagnostics", renderDiagnosticsJson plan.diagnostics)
  ]

private def sourceLabel (source : SourceSpan) : String :=
  s!"{source.path}:{source.startLine}:{source.startColumn}-{source.endLine}:{source.endColumn}"

private def linkageText (result : LinkageResult) : String :=
  let status := if result.matched then "matched" else
    "failed " ++ result.diagnosticCode.getD "FS_LINK_UNKNOWN"
  let target := result.modelSignature.getD "<missing>"
  s!"    [{status}] {result.role.label} {result.receiverIdentity}::{result.soliditySignature} " ++
    s!"selector={result.soliditySelector} -> {target}"

private def invariantText (invariant : InvariantPlan) : String :=
  let getters := canonicalStrings invariant.getterSignatures
  let actions := canonicalStrings invariant.actionSignatures
  let linkage := invariant.linkage.mergeSort fun lhs rhs => linkageKey lhs < linkageKey rhs
  String.intercalate "\n" <| [
    s!"Invariant {invariant.name} ({sourceLabel invariant.source})",
    s!"  lowered: {if invariant.spec.isSome then "yes" else "no"}",
    "  getters: " ++ (if getters.isEmpty then "<none>" else String.intercalate ", " getters),
    s!"  actions: {if actions.isEmpty then "<none>" else String.intercalate ", " actions}",
    "  linkage:"
  ] ++ (if linkage.isEmpty then ["    <none>"] else linkage.map linkageText)

private def diagnosticText (diagnostic : Diagnostic) : String :=
  let location := diagnostic.source.map sourceLabel |>.getD "<global>"
  s!"[{diagnostic.code}] {diagnostic.stage.label} {location}: {diagnostic.reason}\n  remedy: {diagnostic.remedy}"

/-- Deterministic human-readable companion to `renderImportPlanJson`. -/
def renderImportPlanText (plan : ImportPlan) : String :=
  let invariants := plan.invariants.mergeSort fun lhs rhs => invariantKey lhs < invariantKey rhs
  let diagnostics := sortDiagnostics plan.diagnostics
  String.intercalate "\n" <| [
    s!"FoundrySpec import plan v{plan.schemaVersion}",
    s!"toolchain: solc {plan.solcVersion}; forge {plan.forgeVersion}",
    s!"effective invariant config: {plan.effectiveInvariantConfig.compress}",
    ""
  ] ++
  (if invariants.isEmpty then ["Invariants: <none>"] else invariants.map invariantText) ++
  ["", "Diagnostics:"] ++
  (if diagnostics.isEmpty then ["  <none>"] else diagnostics.map diagnosticText)

end Compiler.FoundrySpec
