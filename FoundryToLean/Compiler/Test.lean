import FoundryToLean.Compiler

namespace Compiler.FoundrySpec.Test

open Compiler.CompilationModel
open Verity.FoundrySpec

private def source (line : Nat := 1) : SourceSpan := {
  path := "test/Invariant.t.sol"
  startLine := line
  startColumn := 1
  endLine := line
  endColumn := 24
}

private def expectTrue (label : String) (condition : Bool) : IO Unit := do
  if !condition then
    throw <| IO.userError s!"✗ {label}"
  IO.println s!"✓ {label}"

private def countGetter : GetterBinding := {
  declarationId := 7
  signature := "count()"
  returnType := .uint .w256
  source := source
}

private def countAtMostTen : SolidityExpr :=
  .binary .le .checked
    (.getterCall 7 .direct [] (.uint .w256) source)
    (.uintLiteral 10 none source)
    .bool
    source

private def happyInvariant : SolidityInvariant := {
  name := "invariant_count"
  source := source
  boundaries := [{
    kind := .assert
    condition := countAtMostTen
    message := "count exceeds ten"
    source := source
  }]
}

private def abiFunction (name : String) (inputs outputs : List String)
    (mutability : String := "nonpayable") : AbiFunction := {
  declarationId := none
  name
  inputs := inputs.map fun typeName => { typeName }
  outputs := outputs.map fun typeName => { typeName }
  stateMutability := mutability
  source := source
}

private def model : CompilationModel := {
  name := "Counter"
  fields := []
  constructor := none
  functions := [
    { name := "count", params := [], returnType := some .uint256,
      isView := true, body := [] },
    { name := "set", params := [{ name := "value", ty := .uint256 }],
      returnType := none, body := [] }
  ]
}

private def expectHappyLowering : IO Unit := do
  match lowerInvariant [countGetter] ["set(uint256)"] true happyInvariant with
  | .error diagnostics =>
      throw <| IO.userError s!"happy-path lowering failed: {diagnostics.map (·.code)}"
  | .ok spec =>
      expectTrue "happy-path lowering retains the selected getter"
        (spec.selectedGetterSignatures == ["direct/self::count()"])
      expectTrue "happy-path lowering never drops the selected action"
        (spec.selectedHandlerSignatures == ["set(uint256)"])
      expectTrue "happy-path lowering emits a valid fail-on-revert spec"
        (spec.failOnRevert && spec.invariantName == "invariant_count")

private def expectAbiMismatch : IO Unit := do
  let selected : SelectedSurface := {
    role := .action
    function := abiFunction "set" ["uint8"] []
  }
  let report := linkModel model [selected]
  expectTrue "parameter-type mismatch fails closed with a stable code"
    (report.diagnostics.map (·.code) == ["FS_LINK_PARAMETER_TYPES"])
  expectTrue "a mismatched selected action remains in the linkage result"
    (report.results.length == 1 && report.results.all (fun result => !result.matched))

private def expectMissingGetter : IO Unit := do
  let selected : SelectedSurface := {
    role := .getter
    function := abiFunction "supply" [] ["uint256"] "view"
  }
  let report := linkModel model [selected]
  expectTrue "a referenced getter absent from the model fails closed"
    (report.diagnostics.map (·.code) == ["FS_LINK_GETTER_MISSING"])
  expectTrue "the missing getter is not omitted from deterministic reporting"
    (report.results.map (·.soliditySignature) == ["supply()"])

private def expectMutabilityMismatch : IO Unit := do
  let nonViewModel := { model with
    functions := [{ name := "count", params := [], returnType := some .uint256, body := [] }]
  }
  let selected : SelectedSurface := {
    role := .getter
    function := abiFunction "count" [] ["uint256"] "view"
  }
  let report := linkModel nonViewModel [selected]
  expectTrue "getter mutability mismatch fails closed"
    (report.diagnostics.map (·.code) == ["FS_LINK_MUTABILITY"])

private def expectInvalidModelAbi : IO Unit := do
  let conflictingModel := { model with
    functions := [{
      name := "count"
      params := []
      returnType := some .uint256
      returns := [.bool]
      isView := true
      body := []
    }]
  }
  let selected : SelectedSurface := {
    role := .getter
    function := abiFunction "count" [] ["uint256"] "view"
  }
  let report := linkModel conflictingModel [selected]
  expectTrue "invalid model return declarations fail closed"
    (report.diagnostics.map (·.code) == ["FS_LINK_MODEL_ABI_INVALID"])

private def expectDuplicateModelSurfaceRejected : IO Unit := do
  let duplicateModel := { model with
    functions := [
      { name := "count", params := [], returnType := some .uint256,
        isView := true, body := [] },
      { name := "count", params := [], returnType := some .uint256,
        isView := true, body := [] }
    ]
  }
  let selected : SelectedSurface := {
    role := .getter
    function := abiFunction "count" [] ["uint256"] "view"
  }
  let report := linkModel duplicateModel [selected]
  expectTrue "duplicate exact model entries fail closed instead of linking the first"
    (report.diagnostics.map (·.code) == ["FS_LINK_MODEL_AMBIGUOUS"])
  expectTrue "ambiguous selected surfaces remain visible and unmatched"
    (report.results.length == 1 && report.results.all (fun result => !result.matched))

private def expectLiteralRangeCheck : IO Unit := do
  match lowerExpression [] (.uintLiteral 300 (some .w8) source) with
  | .ok _ => throw <| IO.userError "out-of-range uint8 literal unexpectedly lowered"
  | .error diagnostic =>
      expectTrue "out-of-range narrow literals fail closed"
        (diagnostic.code == "FS_LOWER_LITERAL_RANGE")

private def badInvariant (name operator : String) (line : Nat) : SolidityInvariant := {
  name
  source := source line
  boundaries := [{
    kind := .assert
    condition := .unsupported "BinaryOperation" operator .bool (source line)
    message := "unsupported"
    source := source line
  }]
}

private def expectUnsupportedDeterminism : IO Unit := do
  let first := lowerInvariants [] [] true
    [badInvariant "invariant_z" "**" 9, badInvariant "invariant_a" "?:" 3]
  let second := lowerInvariants [] [] true
    [badInvariant "invariant_a" "?:" 3, badInvariant "invariant_z" "**" 9]
  expectTrue "unsupported diagnostics use the stable lowering code"
    (first.diagnostics.map (·.code) ==
      ["FS_LOWER_UNSUPPORTED_CONSTRUCT", "FS_LOWER_UNSUPPORTED_CONSTRUCT"])
  expectTrue "unsupported diagnostics aggregate deterministically"
    (renderDiagnosticsJson first.diagnostics == renderDiagnosticsJson second.diagnostics)

private def expectDeterministicPlanJson : IO Unit := do
  let selected : List SelectedSurface := [
    { role := .action, function := abiFunction "set" ["uint256"] [] },
    { role := .getter, function := abiFunction "count" [] ["uint256"] "view" }
  ]
  let linkage := linkModel model selected
  let planA : ImportPlan := {
    solcVersion := "0.8.33+commit.64118f21"
    forgeVersion := "1.5.0"
    failOnRevert := true
    effectiveInvariantConfig := Lean.Json.mkObj [("fail_on_revert", Lean.Json.bool true)]
    invariants := [{
      name := "invariant_count"
      source := source
      getterSignatures := ["count()"]
      actionSignatures := ["set(uint256)"]
      linkage := linkage.results
    }]
    diagnostics := linkage.diagnostics
  }
  let planB := { planA with
    invariants := planA.invariants.reverse
    diagnostics := planA.diagnostics.reverse
  }
  expectTrue "full import-plan JSON is byte-deterministic"
    (renderImportPlanJson planA == renderImportPlanJson planB)
  expectTrue "full import-plan report includes effective Forge invariant config"
    ((renderImportPlanJson planA).contains "\"fail_on_revert\":true")
  expectTrue "human import-plan report is byte-deterministic"
    (renderImportPlanText planA == renderImportPlanText planB)

private def expectSourceOnlyToolRequest : IO Unit := do
  let request := standardJsonInput [{ path := "src/Fixture.sol", content := "contract Fixture {}" }]
    |>.compress
  expectTrue "toolchain request selects typed source AST" (request.contains "\"ast\"")
  expectTrue "toolchain request selects canonical ABI" (request.contains "\"abi\"")
  expectTrue "toolchain request never selects bytecode" (!request.contains "bytecode")
  let configured := standardJsonInputWithConfig
    [{ path := "src/Fixture.sol", content := "contract Fixture {}" }]
    (Lean.Json.mkObj [
      ("remappings", Lean.Json.arr #[Lean.Json.str "lib/=lib/"]),
      ("evm_version", Lean.Json.str "prague"),
      ("via_ir", Lean.Json.bool true),
      ("optimizer", Lean.Json.bool true),
      ("optimizer_runs", Lean.Json.num 200)
    ]) |>.compress
  expectTrue "toolchain request forwards effective Forge compilation settings"
    (configured.contains "\"evmVersion\":\"prague\"" &&
      configured.contains "\"viaIR\":true" && configured.contains "\"optimizer\"")
  expectTrue "configured toolchain request still never selects bytecode"
    (!configured.contains "bytecode")

private def syntheticSolc : String := r#"
{
  "sources": {
    "src/Harness.sol": {
      "id": 0,
      "ast": {
        "nodes": [{
          "nodeType": "ContractDefinition", "id": 1, "name": "Harness", "src": "0:19:0",
          "nodes": [{
            "nodeType": "VariableDeclaration", "id": 31, "name": "vm", "constant": true,
            "visibility": "private", "src": "0:1:0",
            "typeDescriptions": {"typeString": "contract Vm"},
            "value": {
              "nodeType": "FunctionCall", "kind": "typeConversion", "arguments": [{
                "nodeType": "FunctionCall", "kind": "typeConversion", "arguments": [{
                  "nodeType": "FunctionCall", "kind": "typeConversion", "arguments": [{
                    "nodeType": "FunctionCall", "kind": "typeConversion", "arguments": [{
                      "nodeType": "FunctionCall", "kind": "functionCall", "arguments": [{
                        "nodeType": "Literal", "kind": "string", "value": "hevm cheat code"
                      }],
                      "expression": {"nodeType": "Identifier", "name": "keccak256", "referencedDeclaration": -8}
                    }],
                    "expression": {"nodeType": "ElementaryTypeNameExpression", "typeName": {"name": "uint256"}}
                  }],
                  "expression": {"nodeType": "ElementaryTypeNameExpression", "typeName": {"name": "uint160"}}
                }],
                "expression": {"nodeType": "ElementaryTypeNameExpression", "typeName": {"name": "address"}}
              }],
              "expression": {"nodeType": "Identifier", "name": "Vm"}
            }
          }, {
            "nodeType": "FunctionDefinition", "id": 2, "name": "invariant_count",
            "visibility": "external", "stateMutability": "view",
            "modifiers": [],
            "parameters": {"parameters": []}, "src": "0:19:0",
            "body": {"statements": [{
              "nodeType": "Return", "src": "0:19:0",
              "expression": {
                "nodeType": "BinaryOperation", "operator": "<=",
                "typeDescriptions": {"typeString": "bool"}, "src": "0:19:0",
                "leftExpression": {
                  "nodeType": "MemberAccess", "referencedDeclaration": 7,
                  "expression": {
                    "nodeType": "Identifier", "name": "target", "referencedDeclaration": 20,
                    "typeDescriptions": {"typeString": "contract Target"}, "src": "0:5:0"
                  },
                  "typeDescriptions": {"typeString": "uint256"}, "src": "0:5:0"
                },
                "rightExpression": {
                  "nodeType": "Literal", "kind": "number", "value": "10",
                  "typeDescriptions": {"typeString": "int_const 10"}, "src": "6:2:0"
                }
              }
            }]}
          }]
        }]
      }
    },
    "src/Target.sol": {
      "id": 1,
      "ast": {
        "nodes": [{
          "nodeType": "ContractDefinition", "id": 6, "name": "Target", "src": "0:18:1",
          "nodes": [
            {
              "nodeType": "VariableDeclaration", "id": 7, "name": "count",
              "visibility": "public", "typeDescriptions": {"typeString": "uint256"},
              "src": "0:8:1"
            },
            {
              "nodeType": "FunctionDefinition", "id": 8, "name": "set",
              "visibility": "external", "stateMutability": "nonpayable",
              "modifiers": [], "parameters": {"parameters": [{}]}, "src": "9:9:1"
            }
          ]
        }]
      }
    }
  },
  "contracts": {
    "src/Harness.sol": {
      "Harness": {"abi": [{
        "type": "function", "name": "invariant_count", "inputs": [],
        "outputs": [{"type": "bool"}], "stateMutability": "view"
      }]}
    },
    "src/Target.sol": {
      "Target": {"abi": [
        {
          "type": "function", "name": "count", "inputs": [],
          "outputs": [{"type": "uint256"}], "stateMutability": "view"
        },
        {
          "type": "function", "name": "set", "inputs": [{"type": "uint256"}],
          "outputs": [], "stateMutability": "nonpayable"
        }
      ]}
    }
  }
}
"#

private def syntheticModifierSolc : String :=
  syntheticSolc.replace
    "\"modifiers\": [],"
    "\"modifiers\": [{\"nodeType\":\"ModifierInvocation\",\"src\":\"0:19:0\"}],"

private def syntheticMalformedSolc : String :=
  syntheticSolc.replace "\"modifiers\": []," "\"malformedModifiers\": [],"

private def syntheticAmbiguousReceiverSolc : String :=
  syntheticSolc.replace
    r#""rightExpression": {
                  "nodeType": "Literal", "kind": "number", "value": "10",
                  "typeDescriptions": {"typeString": "int_const 10"}, "src": "6:2:0"
                }"#
    r#""rightExpression": {
                  "nodeType": "FunctionCall", "kind": "functionCall",
                  "typeDescriptions": {"typeString": "uint256"}, "src": "6:2:0",
                  "expression": {
                    "nodeType": "MemberAccess", "memberName": "count", "referencedDeclaration": 7,
                    "expression": {
                      "nodeType": "Identifier", "name": "other", "referencedDeclaration": 21,
                      "typeDescriptions": {"typeString": "contract Target"}, "src": "6:2:0"
                    },
                    "typeDescriptions": {"typeString": "function () view external returns (uint256)"},
                    "src": "6:2:0"
                  },
                  "arguments": []
                }"#

private def syntheticDynamicReceiverSolc : String :=
  syntheticAmbiguousReceiverSolc.replace
    r#""nodeType": "Identifier", "name": "other", "referencedDeclaration": 21,
                      "typeDescriptions": {"typeString": "contract Target"}, "src": "6:2:0""#
    r#""nodeType": "FunctionCall", "kind": "functionCall",
                      "expression": {
                        "nodeType": "Identifier", "name": "resolveTarget", "referencedDeclaration": 21,
                        "typeDescriptions": {"typeString": "function () view returns (contract Target)"},
                        "src": "6:2:0"
                      },
                      "arguments": [],
                      "typeDescriptions": {"typeString": "contract Target"}, "src": "6:2:0""#

private def syntheticDirectAndConcreteReceiverSolc : String :=
  syntheticAmbiguousReceiverSolc.replace
    r#""nodeType": "Identifier", "name": "other", "referencedDeclaration": 21,
                      "typeDescriptions": {"typeString": "contract Target"}, "src": "6:2:0""#
    r#""nodeType": "Identifier", "name": "this",
                      "typeDescriptions": {"typeString": "contract Harness"}, "src": "6:2:0""#

private def syntheticUnsupportedActionInputSolc : String :=
  syntheticSolc.replace
    r#""type": "function", "name": "set", "inputs": [{"type": "uint256"}]"#
    r#""type": "function", "name": "set", "inputs": [{"type": "bool"}]"#

private def syntheticAssumeSolc : String :=
  syntheticSolc.replace
    r#""nodeType": "Return", "src": "0:19:0",
              "expression": {
                "nodeType": "BinaryOperation", "operator": "<=",
                "typeDescriptions": {"typeString": "bool"}, "src": "0:19:0",
                "leftExpression": {
                  "nodeType": "MemberAccess", "referencedDeclaration": 7,
                  "expression": {
                    "nodeType": "Identifier", "name": "target", "referencedDeclaration": 20,
                    "typeDescriptions": {"typeString": "contract Target"}, "src": "0:5:0"
                  },
                  "typeDescriptions": {"typeString": "uint256"}, "src": "0:5:0"
                },
                "rightExpression": {
                  "nodeType": "Literal", "kind": "number", "value": "10",
                  "typeDescriptions": {"typeString": "int_const 10"}, "src": "6:2:0"
                }
              }"#
    r#""nodeType": "ExpressionStatement", "src": "0:19:0",
              "expression": {
                "nodeType": "FunctionCall", "kind": "functionCall", "src": "0:19:0",
                "typeDescriptions": {"typeString": "tuple()"},
                "expression": {
                  "nodeType": "MemberAccess", "memberName": "assume", "referencedDeclaration": 30,
                  "expression": {
                    "nodeType": "Identifier", "name": "vm", "referencedDeclaration": 31,
                    "typeDescriptions": {"typeString": "contract Vm"}, "src": "0:2:0"
                  },
                  "typeDescriptions": {"typeString": "function (bool) external"}, "src": "0:2:0"
                },
                "arguments": [{
                  "nodeType": "Literal", "kind": "bool", "value": "false",
                  "typeDescriptions": {"typeString": "bool"}, "src": "3:5:0"
                }]
              }"#

private def syntheticOutput (fixture : String) : IO ToolchainOutput := do
  let solc ← match Lean.Json.parse fixture with
    | .ok json => pure json
    | .error error => throw <| IO.userError s!"invalid synthetic solc fixture: {error}"
  pure {
    solcVersion := pinnedSolcVersion
    forgeVersion := pinnedForgeVersion
    sources := [
      { path := "src/Harness.sol", content := String.ofList (List.replicate 256 ' ') },
      { path := "src/Target.sol", content := String.ofList (List.replicate 256 ' ') }
    ]
    config := {
      failOnRevert := true
      invariant := Lean.Json.mkObj [("fail_on_revert", Lean.Json.bool true)]
      raw := Lean.Json.mkObj []
    }
    solc
  }

private def syntheticPlan (fixture : String := syntheticSolc) : IO ImportPlan := do
  let output ← syntheticOutput fixture
  pure <| buildImportPlan output {
    invariantContract := "Harness"
    targetContracts := ["Target"]
  } model

private def expectTypedDecodeDiscoveryPipeline : IO Unit := do
  let plan ← syntheticPlan
  expectTrue "typed AST discovery finds the selected invariant" (plan.invariants.length == 1)
  expectTrue "end-to-end pipeline retains the canonical lowered IR"
    (plan.invariants.all (·.spec.isSome))
  expectTrue "typed AST discovery links every getter and action"
    (plan.invariants.all fun invariant =>
      invariant.getterSignatures == ["src/Harness.sol:Harness.declaration20::count()"] &&
      invariant.actionSignatures == ["src/Target.sol:Target.explicit::set(uint256)"] &&
      invariant.linkage.length == 2 && invariant.linkage.all (·.matched))
  expectTrue "end-to-end import plan has no diagnostics" plan.diagnostics.isEmpty

private def expectInvariantModifiersRejected : IO Unit := do
  let plan ← syntheticPlan syntheticModifierSolc
  expectTrue "invariant modifiers fail closed with a stable discovery diagnostic"
    (plan.diagnostics.map (·.code) == ["FS_DISCOVER_INVARIANT_MODIFIER"])

private def expectMalformedAstRejected : IO Unit := do
  let output ← syntheticOutput syntheticMalformedSolc
  match decodeSolcOutput output with
  | .ok _ => throw <| IO.userError "malformed typed AST unexpectedly decoded"
  | .error diagnostics =>
      expectTrue "malformed typed AST fields fail with structured stable diagnostics"
        (!diagnostics.isEmpty && diagnostics.all (·.code == "FS_AST_FIELD_MISSING"))

private def expectGetterReceiversRemainDistinct : IO Unit := do
  let plan ← syntheticPlan syntheticAmbiguousReceiverSolc
  expectTrue "different contract receivers are not collapsed by declaration id"
    (plan.diagnostics.isEmpty && plan.invariants.all fun invariant =>
      invariant.getterSignatures.length == 2 &&
      invariant.getterSignatures.eraseDups.length == 2)

private def expectDynamicGetterReceiverRejected : IO Unit := do
  let plan ← syntheticPlan syntheticDynamicReceiverSolc
  expectTrue "dynamic getter receivers fail closed instead of being treated as direct calls"
    (plan.diagnostics.map (·.code) ==
      ["FS_DISCOVER_GETTER_RECEIVER_UNSUPPORTED", "FS_LOWER_GETTER_NOT_DISCOVERED"])

private def expectDirectAndConcreteGetterReceiversRemainDistinct : IO Unit := do
  let plan ← syntheticPlan syntheticDirectAndConcreteReceiverSolc
  expectTrue "direct/self and concrete getter receivers are not collapsed"
    (plan.diagnostics.isEmpty && plan.invariants.all fun invariant =>
      invariant.getterSignatures.length == 2 &&
      invariant.getterSignatures.eraseDups.length == 2)

private def expectDuplicateActionReceiversPreserved : IO Unit := do
  let output ← syntheticOutput syntheticSolc
  let decoded ← match decodeSolcOutput output with
    | .ok value => pure value
    | .error diagnostics =>
        throw <| IO.userError s!"synthetic decode failed: {reprStr diagnostics}"
  let target ← match decoded.contracts.find? (·.name == "Target") with
    | some value => pure value
    | none => throw <| IO.userError "synthetic target contract missing"
  let duplicate := { target with
    name := "OtherTarget"
    sourcePath := "src/OtherTarget.sol"
  }
  let selected := discoverImport { decoded with contracts := decoded.contracts ++ [duplicate] } {
    invariantContract := "Harness"
    targetContracts := ["Target", "OtherTarget"]
    targetSelectors := ["set(uint256)"]
  }
  expectTrue "duplicate action signatures on different targets retain receiver identity"
    (selected.diagnostics.isEmpty && selected.actions.length == 2 &&
      (selected.actions.map (·.runtimeKey) |>.eraseDups |>.length) == 2)

private def expectUnsupportedActionInputRejected : IO Unit := do
  let output ← syntheticOutput syntheticUnsupportedActionInputSolc
  let decoded ← match decodeSolcOutput output with
    | .ok value => pure value
    | .error diagnostics =>
        throw <| IO.userError s!"synthetic decode failed: {reprStr diagnostics}"
  let selected := discoverImport decoded {
    invariantContract := "Harness"
    targetContracts := ["Target"]
  }
  expectTrue "non-uint256 action inputs fail closed before handler linkage"
    (selected.diagnostics.map (·.code) == ["FS_DISCOVER_ACTION_INPUT_UNSUPPORTED"])

private def expectReturnValueIgnored : IO Unit := do
  let plan ← syntheticPlan
  let spec ← match plan.invariants.head?.bind (·.spec) with
    | some value => pure value
    | none => throw <| IO.userError "synthetic return invariant did not lower"
  let runtimeModel : Verity.FoundrySpec.Model := {
    uintGetters := [{
      abiSignature := "src/Harness.sol:Harness.declaration20::count()"
      width := .w256
      read := fun _ => .value (11 : Verity.Uint256)
    }]
    boolGetters := []
  }
  expectTrue "Forge ignores a successful invariant function's false boolean return value"
    (evalChecks runtimeModel Verity.defaultState spec.checks == .value ())

private def expectVmAssumeBoundary : IO Unit := do
  let plan ← syntheticPlan syntheticAssumeSolc
  expectTrue "vm.assume is decoded as the Foundry discard boundary" plan.diagnostics.isEmpty
  let spec ← match plan.invariants.head?.bind (·.spec) with
    | some value => pure value
    | none => throw <| IO.userError "synthetic vm.assume invariant did not lower"
  expectTrue "a false vm.assume condition discards rather than violates the path"
    (match evalChecks { uintGetters := [], boolGetters := [] }
        Verity.defaultState spec.checks with
      | .failure (.assumeFail _) => true
      | _ => false)

private def expectStaticTargetSelectors : IO Unit := do
  let output ← syntheticOutput syntheticSolc
  let decoded ← match decodeSolcOutput output with
    | .ok value => pure value
    | .error diagnostics =>
        throw <| IO.userError s!"synthetic decode failed: {reprStr diagnostics}"
  let selected := discoverImport decoded {
    invariantContract := "Harness"
    targetContracts := ["Target"]
    targetSelectors := ["set(uint256)"]
  }
  expectTrue "exact static targetSelector selects one action"
    (selected.diagnostics.isEmpty &&
      selected.actions.map (·.function.signature) == ["set(uint256)"])
  let missing := discoverImport decoded {
    invariantContract := "Harness"
    targetContracts := ["Target"]
    targetSelectors := ["reset()"]
  }
  expectTrue "unknown static targetSelector fails closed with a stable diagnostic"
    (missing.diagnostics.map (·.code) == ["FS_DISCOVER_TARGET_SELECTOR_MISSING"])

unsafe def runTests : IO Unit := do
  expectHappyLowering
  expectAbiMismatch
  expectMissingGetter
  expectMutabilityMismatch
  expectInvalidModelAbi
  expectDuplicateModelSurfaceRejected
  expectLiteralRangeCheck
  expectUnsupportedDeterminism
  expectDeterministicPlanJson
  expectSourceOnlyToolRequest
  expectTypedDecodeDiscoveryPipeline
  expectInvariantModifiersRejected
  expectMalformedAstRejected
  expectGetterReceiversRemainDistinct
  expectDynamicGetterReceiverRejected
  expectDirectAndConcreteGetterReceiversRemainDistinct
  expectDuplicateActionReceiversPreserved
  expectUnsupportedActionInputRejected
  expectReturnValueIgnored
  expectVmAssumeBoundary
  expectStaticTargetSelectors

#eval! runTests

end Compiler.FoundrySpec.Test
