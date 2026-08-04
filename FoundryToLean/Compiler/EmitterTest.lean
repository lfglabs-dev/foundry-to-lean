import FoundryToLean.Compiler.Emitter

namespace Compiler.FoundrySpec.EmitterTest

open Verity.FoundrySpec

private def expect (label : String) (condition : Bool) : IO Unit :=
  if condition then
    IO.println s!"✓ {label}"
  else
    throw <| IO.userError s!"test failed: {label}"

private def span : SourceSpan where
  path := "test/CounterInvariant.t.sol"
  startLine := 10
  startColumn := 3
  endLine := 10
  endColumn := 30

private def fixtureSpec : FoundrySpecIR where
  version := .v1
  source := span
  invariantName := "invariant_count"
  checks := [.assert (.uintEq (.uintGetter .w256 "count()") (.uint .w256 ⟨0, by decide⟩))
    "count must stay zero"]
  selectedGetterSignatures := ["count()"]
  selectedHandlerSignatures := ["set(uint256)"]
  failOnRevert := true

private def runTests : IO Unit := do
  let artifact := renderGeneratedLean `Consumer.CounterModel `Consumer [fixtureSpec]
  let fixtureName := generatedIdentifier "invariant_count"
  expect "generated identifiers distinguish escaped Solidity names"
    (generatedIdentifier "invariant_$" != generatedIdentifier "invariant__x36_")
  expect "generated identifiers remain valid Lean identifiers"
    (generatedIdentifier "invariant_$" |>.toList |>.all Lean.isIdRest)
  expect "emitter uses one deterministic generated artifact"
    (artifact.relativePath == "FoundryGenerated.lean")
  expect "generated artifact imports the consumer model module"
    (artifact.content.contains "import Consumer.CounterModel")
  expect "generated artifact contains the lowered invariant definition"
    (artifact.content.contains s!"def {fixtureName}Spec : FoundrySpecIR")
  expect "generated artifact contains the initial-state obligation stub"
    (artifact.content.contains s!"def {fixtureName}InitialObligation")
  expect "generated artifact contains the preservation obligation stub"
    (artifact.content.contains s!"def {fixtureName}PreservationObligation")
  expect "generated artifact binds the foundryInitial convention"
    (artifact.content.contains "Consumer.foundryInitial")
  expect "generated artifact binds ContractResult-backed handlers"
    (artifact.content.contains "Consumer.foundryHandlers")
  expect "generated artifact never inserts proof placeholders"
    (!artifact.content.contains "sorry")
  expect "generated artifact never inserts project-defined axioms"
    (!artifact.content.contains "axiom ")
  expect "generated header separates user-owned proof files"
    (artifact.content.contains "USER-OWNED PROOF FILES ARE NEVER MODIFIED")

#eval runTests

end Compiler.FoundrySpec.EmitterTest
