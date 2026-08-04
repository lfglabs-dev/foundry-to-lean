import FoundryToLean.Compiler.Types

/-!
Typed decoding and discovery for pinned `solc --standard-json` source AST/ABI
output.  Unknown expression/statement nodes are retained as typed unsupported
constructs so lowering can aggregate stable fail-closed diagnostics.
-/

namespace Compiler.FoundrySpec

open Lean
open Verity.FoundrySpec

private structure CatalogEntry where
  id : Nat
  path : String
  content : String

private def decodeDiagnostic (code reason remedy : String)
    (source : Option SourceSpan := none) : Diagnostic := {
  code
  stage := .decode
  source
  reason
  remedy
}

private def discoveryDiagnostic (code reason remedy : String)
    (source : Option SourceSpan := none) : Diagnostic := {
  code
  stage := .discover
  source
  reason
  remedy
}

private def required (node : Json) (name : String) : Except Diagnostic Json :=
  node.getObjVal? name |>.mapError fun error =>
    decodeDiagnostic "FS_AST_FIELD_MISSING"
      s!"Missing or invalid typed-AST field {name}: {error}"
      "Regenerate artifacts with pinned solc 0.8.33; do not hand-edit standard JSON."

private def requiredString (node : Json) (name : String) : Except Diagnostic String := do
  (← required node name).getStr? |>.mapError fun error =>
    decodeDiagnostic "FS_AST_FIELD_TYPE"
      s!"Typed-AST field {name} is not a string: {error}"
      "Regenerate artifacts with pinned solc 0.8.33."

private def requiredNat (node : Json) (name : String) : Except Diagnostic Nat := do
  (← required node name).getNat? |>.mapError fun error =>
    decodeDiagnostic "FS_AST_FIELD_TYPE"
      s!"Typed-AST field {name} is not a natural number: {error}"
      "Regenerate artifacts with pinned solc 0.8.33."

private def requiredArray (node : Json) (name : String) : Except Diagnostic (Array Json) := do
  (← required node name).getArr? |>.mapError fun error =>
    decodeDiagnostic "FS_AST_FIELD_TYPE"
      s!"Typed-AST field {name} is not an array: {error}"
      "Regenerate artifacts with pinned solc 0.8.33."

private def optionalString (node : Json) (name : String) : Option String :=
  (node.getObjVal? name >>= Json.getStr?).toOption

private def optionalBool (node : Json) (name : String) : Option Bool :=
  (node.getObjVal? name >>= Json.getBool?).toOption

private def optionalNat (node : Json) (name : String) : Option Nat :=
  (node.getObjVal? name >>= Json.getNat?).toOption

private def optionalInt (node : Json) (name : String) : Option Int :=
  (node.getObjVal? name).toOption.bind fun value => value.compress.toInt?

private def bytePosition (content : String) (offset : Nat) : Nat × Nat := Id.run do
  let bytes := content.toUTF8
  let stop := min offset bytes.size
  let mut line := 1
  let mut column := 1
  for index in [0:stop] do
    if bytes.get! index == 10 then
      line := line + 1
      column := 1
    else
      column := column + 1
  return (line, column)

private def sourceSpan (catalog : List CatalogEntry) (node : Json) : Except Diagnostic SourceSpan := do
  let raw ← requiredString node "src"
  match raw.splitOn ":" with
  | [startText, lengthText, sourceIdText] =>
      let invalid := decodeDiagnostic "FS_AST_SOURCE_INVALID"
        s!"Invalid typed-AST source span {raw}"
        "Regenerate source spans with pinned solc 0.8.33."
      let start ← match startText.toNat? with
        | some value => pure value
        | none => throw invalid
      let length ← match lengthText.toNat? with
        | some value => pure value
        | none => throw invalid
      let sourceId ← match sourceIdText.toNat? with
        | some value => pure value
        | none => throw invalid
      let entry ← match catalog.find? fun entry => entry.id == sourceId with
        | some entry => pure entry
        | none => throw <| (decodeDiagnostic
            "FS_AST_SOURCE_UNKNOWN"
            (s!"Typed-AST span refers to unknown source id {sourceId}")
            "Request AST output for every Solidity source included in standard JSON."
            (source := none))
      let byteCount := entry.content.toUTF8.size
      if start > byteCount || start + length > byteCount then
        throw <| decodeDiagnostic "FS_AST_SOURCE_RANGE"
          s!"Typed-AST source span {raw} exceeds the {byteCount}-byte source {entry.path}"
          "Regenerate the AST from the exact source content supplied to standard-json."
          (source := none)
      let (startLine, startColumn) := bytePosition entry.content start
      let (endLine, endColumn) := bytePosition entry.content (start + length)
      pure { path := entry.path, startLine, startColumn, endLine, endColumn }
  | _ =>
      throw <| decodeDiagnostic "FS_AST_SOURCE_INVALID"
        s!"Invalid typed-AST source span {raw}"
        "Regenerate source spans with pinned solc 0.8.33."
        (source := none)

private def widthFromBits? : Nat → Option UIntWidth
  | 8 => some .w8
  | 16 => some .w16
  | 32 => some .w32
  | 64 => some .w64
  | 128 => some .w128
  | 256 => some .w256
  | _ => none

private def decodeTypeString (typeString : String) : SolidityType :=
  if typeString == "bool" then .bool
  else if typeString == "uint" then .uint .w256
  else if typeString.startsWith "uint" then
    match (typeString.drop 4).toString.toNat? >>= widthFromBits? with
    | some width => .uint width
    | none => .unsupported typeString
  else if typeString.startsWith "int_const " || typeString.startsWith "rational_const " then
    .literalNumber
  else
    .unsupported typeString

private def nodeType (node : Json) : SolidityType :=
  match node.getObjVal? "typeDescriptions" >>= (·.getObjVal? "typeString") >>= Json.getStr? with
  | .ok typeString => decodeTypeString typeString
  | .error _ => .unsupported "missing typeDescriptions.typeString"

private def decodeBinaryOperator : String → BinaryOperator
  | "+" => .add
  | "-" => .sub
  | "*" => .mul
  | "/" => .div
  | "%" => .mod
  | "==" => .eq
  | "!=" => .neq
  | "<" => .lt
  | "<=" => .le
  | ">" => .gt
  | ">=" => .ge
  | "&&" => .and
  | "||" => .or
  | other => .unsupported other

private def getterReceiver (callee : Json) : GetterReceiver :=
  if optionalString callee "nodeType" != some "MemberAccess" then
    .direct
  else
    match (callee.getObjVal? "expression").toOption with
    | none => .unsupported "missing expression"
    | some receiver =>
        if optionalString receiver "nodeType" == some "Identifier" &&
            optionalString receiver "name" == some "this" then
          .direct
        else
          match optionalNat receiver "referencedDeclaration" with
          | some declarationId => .declaration declarationId
          | none => .unsupported (optionalString receiver "nodeType" |>.getD "unknown")

private partial def decodeExpression (catalog : List CatalogEntry) (mode : ArithmeticMode)
    (node : Json) : Except Diagnostic SolidityExpr := do
  let source ← sourceSpan catalog node
  let kind ← requiredString node "nodeType"
  match kind with
  | "Literal" =>
      let literalKind ← requiredString node "kind"
      let value ← requiredString node "value"
      match literalKind with
      | "bool" =>
          if value == "true" then pure (.boolLiteral true source)
          else if value == "false" then pure (.boolLiteral false source)
          else pure (.unsupported kind value .bool source)
      | "number" =>
          match value.toNat? with
          | some number =>
              let inferred := match nodeType node with
                | .uint width => some width
                | _ => none
              pure (.uintLiteral number inferred source)
          | none => pure (.unsupported kind value (nodeType node) source)
      | _ => pure (.unsupported kind literalKind (nodeType node) source)
  | "Identifier" | "MemberAccess" =>
      match optionalNat node "referencedDeclaration" with
      | some declarationId =>
          pure (.getterCall declarationId (getterReceiver node) [] (nodeType node) source)
      | none => pure (.unsupported kind "missing referencedDeclaration" (nodeType node) source)
  | "UnaryOperation" =>
      let operator ← requiredString node "operator"
      let inner ← decodeExpression catalog mode (← required node "subExpression")
      pure (.unary (if operator == "!" then .not else .unsupported operator)
        inner (nodeType node) source)
  | "BinaryOperation" =>
      let operator ← requiredString node "operator"
      let lhs ← decodeExpression catalog mode (← required node "leftExpression")
      let rhs ← decodeExpression catalog mode (← required node "rightExpression")
      pure (.binary (decodeBinaryOperator operator) mode lhs rhs (nodeType node) source)
  | "FunctionCall" =>
      let callKind := optionalString node "kind" |>.getD "functionCall"
      let arguments ← requiredArray node "arguments"
      if callKind == "typeConversion" then
        match nodeType node, arguments.toList with
        | .uint width, [argument] =>
            pure (.cast width (← decodeExpression catalog mode argument) source)
        | target, _ => pure (.unsupported kind s!"type conversion to {reprStr target}"
            (nodeType node) source)
      else
        let callee ← required node "expression"
        match optionalNat callee "referencedDeclaration" with
        | none => pure (.unsupported kind "callee has no declaration id" (nodeType node) source)
        | some declarationId =>
            let decoded ← arguments.toList.mapM (decodeExpression catalog mode)
            pure (.getterCall declarationId (getterReceiver callee)
              decoded (nodeType node) source)
  | _ => pure (.unsupported kind "" (nodeType node) source)

private def callName? (call : Json) : Option String := do
  let callee ← (call.getObjVal? "expression").toOption
  optionalString callee "name" <|> optionalString callee "memberName"

private def singleArgument? (call : Json) : Option Json := do
  let arguments ← (call.getObjVal? "arguments" >>= Json.getArr?).toOption
  match arguments.toList with
  | [argument] => some argument
  | _ => none

private def conversionName? (call : Json) : Option String := do
  guard (optionalString call "nodeType" == some "FunctionCall")
  guard (optionalString call "kind" == some "typeConversion")
  let expression ← (call.getObjVal? "expression").toOption
  optionalString expression "name" <|> do
    let typeName ← (expression.getObjVal? "typeName").toOption
    optionalString typeName "name"

private def conversionArgument? (call : Json) (expected : String) : Option Json := do
  guard (conversionName? call == some expected)
  singleArgument? call

/-- Authenticate the standard Foundry cheatcode address expression rather than
trusting the lexical names `vm` and `Vm`. A matching receiver calls the fixed
HEVM address even if the surrounding interface was user-authored. -/
private def canonicalVmInitializer (value : Json) : Bool :=
  (do
    let addressCall ← conversionArgument? value "Vm"
    let uint160Call ← conversionArgument? addressCall "address"
    let uint256Call ← conversionArgument? uint160Call "uint160"
    let keccakCall ← conversionArgument? uint256Call "uint256"
    guard (optionalString keccakCall "nodeType" == some "FunctionCall")
    let keccakExpression ← (keccakCall.getObjVal? "expression").toOption
    guard (optionalString keccakExpression "name" == some "keccak256")
    let declarationId ← optionalInt keccakExpression "referencedDeclaration"
    guard (declarationId < 0)
    let literal ← singleArgument? keccakCall
    guard (optionalString literal "nodeType" == some "Literal")
    guard (optionalString literal "kind" == some "string")
    guard (optionalString literal "value" == some "hevm cheat code")
    pure ()).isSome

private def authenticatedVmReceivers (contracts : List Json) : List Nat :=
  contracts.flatMap fun contract =>
    match contract.getObjVal? "nodes" >>= Json.getArr? with
    | .error _ => []
    | .ok nodes => nodes.toList.filterMap fun node => do
        guard (optionalString node "nodeType" == some "VariableDeclaration")
        guard (optionalString node "name" == some "vm")
        guard (optionalBool node "constant" == some true)
        let descriptions ← (node.getObjVal? "typeDescriptions").toOption
        guard (optionalString descriptions "typeString" == some "contract Vm")
        let value ← (node.getObjVal? "value").toOption
        guard (canonicalVmInitializer value)
        optionalNat node "id"

/-- Solidity's built-in `assert` and `require` carry negative declaration ids.
User-defined functions with the same names must not be accepted as boundaries. -/
private def builtinAssertionName? (call : Json) : Option String := do
  let callee ← (call.getObjVal? "expression").toOption
  guard (optionalString callee "nodeType" == some "Identifier")
  let declarationId ← optionalInt callee "referencedDeclaration"
  guard (declarationId < 0)
  let name ← optionalString callee "name"
  guard (name == "assert" || name == "require")
  pure name

/-- Recognize the canonical forge-std cheatcode receiver shape. Calls merely
named `assume` on another receiver remain unsupported. -/
private def vmAssumeName? (authenticatedReceivers : List Nat) (call : Json) : Option String := do
  let callee ← (call.getObjVal? "expression").toOption
  guard (optionalString callee "nodeType" == some "MemberAccess")
  guard (optionalString callee "memberName" == some "assume")
  let receiver ← (callee.getObjVal? "expression").toOption
  guard (optionalString receiver "nodeType" == some "Identifier")
  guard (optionalString receiver "name" == some "vm")
  let receiverDeclarationId ← optionalNat receiver "referencedDeclaration"
  guard (authenticatedReceivers.contains receiverDeclarationId)
  let descriptions ← (receiver.getObjVal? "typeDescriptions").toOption
  let receiverType ← optionalString descriptions "typeString"
  guard (receiverType == "contract Vm")
  pure "assume"

private def boundaryName? (authenticatedReceivers : List Nat) (call : Json) : Option String :=
  builtinAssertionName? call <|> vmAssumeName? authenticatedReceivers call

private def unsupportedBoundary (source : SourceSpan) (kind detail : String) : SolidityBoundary := {
  kind := .assert
  condition := .unsupported kind detail .bool source
  message := s!"unsupported {kind}"
  source
}

private def literalRequireMessage? (node : Json) : Option String := do
  guard (optionalString node "nodeType" == some "Literal")
  let kind ← optionalString node "kind"
  guard (kind == "string" || kind == "unicodeString")
  optionalString node "value"

private def assertionKind : String → BoundaryKind
  | "require" => .require
  | "assume" => .assume
  | _ => .assert

mutual
private partial def decodeStatement (catalog : List CatalogEntry)
    (authenticatedVmReceiverIds : List Nat) (mode : ArithmeticMode)
    (statement : Json) : Except Diagnostic (List SolidityBoundary) := do
  let kind ← requiredString statement "nodeType"
  let source ← sourceSpan catalog statement
  match kind with
  | "Block" =>
      let decoded ← decodeStatements catalog authenticatedVmReceiverIds mode
        (← requiredArray statement "statements")
      pure decoded.toList
  | "UncheckedBlock" =>
      let decoded ← decodeStatements catalog authenticatedVmReceiverIds .wrapping
        (← requiredArray statement "statements")
      pure decoded.toList
  | "Return" =>
      match (statement.getObjVal? "expression").toOption with
      | some expression =>
          let condition ← decodeExpression catalog mode expression
          pure [{
            kind := .returnValue
            condition
            message := "boolean return expression"
            source
          }]
      | none => pure [unsupportedBoundary source kind "return without expression"]
  | "ExpressionStatement" =>
      let expression ← required statement "expression"
      if optionalString expression "nodeType" != some "FunctionCall" then
        pure [unsupportedBoundary source kind "non-call expression statement"]
      else
        match boundaryName? authenticatedVmReceiverIds expression with
        | none =>
            pure [unsupportedBoundary source "FunctionCall"
              (callName? expression |>.getD "<unknown-call>")]
        | some name =>
            let arguments ← requiredArray expression "arguments"
            match name, arguments.toList with
            | "assert", [condition] | "assume", [condition] =>
                pure [{
                  kind := assertionKind name
                  condition := (← decodeExpression catalog mode condition)
                  message := name
                  source
                }]
            | "require", [condition] =>
                pure [{
                  kind := .require
                  condition := (← decodeExpression catalog mode condition)
                  message := "require"
                  source
                }]
            | "require", [condition, message] =>
                match literalRequireMessage? message with
                | some literal => pure [{
                    kind := .require
                    condition := (← decodeExpression catalog mode condition)
                    message := literal
                    source
                  }]
                | none => pure [unsupportedBoundary source "FunctionCall"
                    "require message must be a string literal"]
            | _, _ => pure [unsupportedBoundary source "FunctionCall"
                s!"{name} has unsupported argument arity"]
  | _ => pure [unsupportedBoundary source kind "statement is outside FoundrySpec V1"]

private partial def decodeStatements (catalog : List CatalogEntry)
    (authenticatedVmReceiverIds : List Nat) (mode : ArithmeticMode)
    (statements : Array Json) : Except Diagnostic (Array SolidityBoundary) := do
  let nested ← statements.toList.mapM (decodeStatement catalog authenticatedVmReceiverIds mode)
  pure (nested.flatten.toArray)
end

private partial def canonicalAbiType (parameter : Json) : Except Diagnostic String := do
  let typeName ← requiredString parameter "type"
  if typeName.startsWith "tuple" then
    let components ← requiredArray parameter "components"
    let canonical ← components.toList.mapM canonicalAbiType
    let suffix := (typeName.drop 5).toString
    pure ("(" ++ String.intercalate "," canonical ++ ")" ++ suffix)
  else
    pure typeName

private def decodeAbi (contractSource : SourceSpan) (abi : Array Json) :
    Except (List Diagnostic) (List AbiFunction) :=
  let outcomes := abi.toList.map fun entry => do
    let entryType ← requiredString entry "type"
    if entryType != "function" then pure none else
      let name ← requiredString entry "name"
      let inputs ← requiredArray entry "inputs" >>= fun values => values.toList.mapM canonicalAbiType
      let outputs ← requiredArray entry "outputs" >>= fun values => values.toList.mapM canonicalAbiType
      let stateMutability ← requiredString entry "stateMutability"
      pure (some ({
        name
        inputs := inputs.map fun typeName => { typeName }
        outputs := outputs.map fun typeName => { typeName }
        stateMutability
        source := contractSource
      } : AbiFunction))
  let errors := outcomes.filterMap fun
    | .error error => some error
    | .ok _ => none
  if errors.isEmpty then
    .ok (outcomes.filterMap fun | .ok value => value | .error _ => none)
  else
    .error (sortDiagnostics errors)

private def decodeFunction (catalog : List CatalogEntry) (authenticatedVmReceiverIds : List Nat)
    (node : Json) :
    Except Diagnostic DecodedFunction := do
  let declarationId ← requiredNat node "id"
  let name ← requiredString node "name"
  let visibility ← requiredString node "visibility"
  let stateMutability ← requiredString node "stateMutability"
  let source ← sourceSpan catalog node
  let parameters ← required node "parameters" >>= fun value => requiredArray value "parameters"
  let modifiers ← requiredArray node "modifiers"
  let modifierCount := modifiers.size
  let invariant ←
    if name.startsWith "invariant_" then
      match (node.getObjVal? "body").toOption with
      | none => pure (some ({
          name
          source
          boundaries := [unsupportedBoundary source "FunctionDefinition" "invariant has no body"]
        } : SolidityInvariant))
      | some body =>
          let statements ← requiredArray body "statements"
          let boundaries := (← decodeStatements catalog authenticatedVmReceiverIds .checked statements).toList
          pure (some ({ name := name, source := source, boundaries } : SolidityInvariant))
    else
      pure none
  let setupBody := if name == "setUp" then (node.getObjVal? "body").toOption.map (·.compress) else none
  pure {
    declarationId
    name
    visibility
    stateMutability
    parameterCount := parameters.size
    modifierCount
    selectorHex := optionalString node "functionSelector"
    source
    invariant
    setupBody
  }

private def decodeVariable (catalog : List CatalogEntry) (node : Json) :
    Except Diagnostic DecodedVariable := do
  let typeString ← required node "typeDescriptions" >>= fun value =>
    requiredString value "typeString"
  pure {
    declarationId := (← requiredNat node "id")
    name := (← requiredString node "name")
    visibility := (← requiredString node "visibility")
    variableType := nodeType node
    typeString
    source := (← sourceSpan catalog node)
  }

private def hexDigit (value : Nat) : Char :=
  if value < 10 then Char.ofNat ('0'.toNat + value)
  else Char.ofNat ('a'.toNat + value - 10)

private def selectorHex (selector : Nat) : String :=
  String.ofList ((List.range 8).map fun index =>
    hexDigit ((selector / (16 ^ (7 - index))) % 16))

private def enrichAbi (functions : List DecodedFunction) (variables : List DecodedVariable)
    (abi : List AbiFunction) : List AbiFunction :=
  abi.map fun entry =>
    let exactSelector := functions.find? fun fn =>
      fn.selectorHex == some (selectorHex entry.selector)
    let sameShape := functions.filter fun fn =>
      fn.name == entry.name && fn.parameterCount == entry.inputs.length
    let functionMatch := exactSelector <|> (if sameShape.length == 1 then sameShape.head? else none)
    match functionMatch with
    | some fn => {
        entry with
        declarationId := some fn.declarationId
        source := fn.source
      }
    | none =>
        match variables.find? fun declaration =>
          declaration.visibility == "public" && declaration.name == entry.name && entry.inputs.isEmpty
        with
        | some variableDecl => {
            entry with
            declarationId := some variableDecl.declarationId
            source := variableDecl.source
          }
        | none => entry

private def contractAbiJson? (solc : Json) (path name : String) : Option (Array Json) := do
  let contracts ← (solc.getObjVal? "contracts").toOption
  let byPath ← (contracts.getObjVal? path).toOption
  let artifact ← (byPath.getObjVal? name).toOption
  (artifact.getObjVal? "abi" >>= Json.getArr?).toOption

private def decodeContract (catalog : List CatalogEntry) (authenticatedVmReceiverIds : List Nat)
    (solc : Json) (path : String)
    (node : Json) : Except (List Diagnostic) DecodedContract :=
  let decoded : Except Diagnostic DecodedContract := do
    let name ← requiredString node "name"
    let source ← sourceSpan catalog node
    let nodes ← requiredArray node "nodes"
    let functionOutcomes := nodes.toList.filterMap fun child =>
      if optionalString child "nodeType" == some "FunctionDefinition" then
        some (decodeFunction catalog authenticatedVmReceiverIds child)
      else none
    let variableOutcomes := nodes.toList.filterMap fun child =>
      if optionalString child "nodeType" == some "VariableDeclaration" then
        some (decodeVariable catalog child)
      else none
    let childErrors := (functionOutcomes.filterMap fun
      | .error error => some error | .ok _ => none) ++
      (variableOutcomes.filterMap fun | .error error => some error | .ok _ => none)
    if !childErrors.isEmpty then throw childErrors.head!
    let functions := functionOutcomes.filterMap fun | .ok fn => some fn | .error _ => none
    let variables := variableOutcomes.filterMap fun | .ok value => some value | .error _ => none
    let abiJson ← match contractAbiJson? solc path name with
      | some value => pure value
      | none => throw <| (decodeDiagnostic
          "FS_ABI_MISSING"
          (s!"solc output has no ABI for {path}:{name}")
          "Request ABI output for every selected contract."
          (source := some source))
    let abi ← match decodeAbi source abiJson with
      | .ok value => pure value
      | .error errors => throw errors.head!
    pure {
      sourcePath := path
      name
      source
      functions
      variables
      abi := enrichAbi functions variables abi
    }
  match decoded with
  | .ok value => .ok value
  | .error error => .error [error]

private def sourceContent? (sources : List SourceInput) (path : String) : Option String :=
  (sources.find? fun input => input.path == path).map (·.content)

private def catalogFromOutput (output : ToolchainOutput) : Except (List Diagnostic) (List CatalogEntry) :=
  match output.solc.getObjVal? "sources" >>= Json.getObj? with
  | .error error => .error [decodeDiagnostic "FS_SOLC_SOURCES_MISSING"
      s!"solc output has no typed source map: {error}"
      "Request source AST output from pinned solc."]
  | .ok sources =>
      let outcomes := sources.toList.map fun (path, artifact) => do
        let id ← requiredNat artifact "id"
        match sourceContent? output.sources path with
        | some content => pure ({
            id := id
            path := path
            content := content
          } : CatalogEntry)
        | none => throw <| (decodeDiagnostic
            "FS_SOURCE_CONTENT_MISSING"
            (s!"No original source content is available for {path}")
            "Preserve the exact standard-json source input for source-span decoding."
            (source := none))
      let errors := outcomes.filterMap fun | .error error => some error | .ok _ => none
      if errors.isEmpty then
        .ok (outcomes.filterMap fun | .ok value => some value | .error _ => none)
      else
        .error (sortDiagnostics errors)

/-- Decode source contracts, typed invariant boundaries, declaration ids, source
spans, and canonical ABI surfaces from the pinned toolchain result. -/
def decodeSolcOutput (output : ToolchainOutput) : Except (List Diagnostic) DecodedSolc := do
  let catalog ← catalogFromOutput output
  let sources ← output.solc.getObjVal? "sources" >>= Json.getObj? |>.mapError fun error =>
    [decodeDiagnostic "FS_SOLC_SOURCES_MISSING" error "Request typed source AST output."]
  let sourceOutcomes : List (Except (List Diagnostic) (String × Array Json)) :=
    sources.toList.map fun (path, artifact) =>
    match artifact.getObjVal? "ast" >>= (·.getObjVal? "nodes") >>= Json.getArr? with
    | .error error => .error [decodeDiagnostic "FS_AST_MISSING"
        s!"Source {path} has no typed AST: {error}"
        "Request the source-level ast output selector from pinned solc."]
    | .ok nodes => .ok (path, nodes)
  let sourceErrors := sourceOutcomes.flatMap fun | .error errors => errors | .ok _ => []
  if !sourceErrors.isEmpty then
    throw (sortDiagnostics sourceErrors)
  let sourceNodes := sourceOutcomes.filterMap fun | .ok value => some value | .error _ => none
  let contractNodes := sourceNodes.flatMap fun (_, nodes) => nodes.toList.filter fun node =>
    optionalString node "nodeType" == some "ContractDefinition"
  let authenticatedVmReceiverIds := authenticatedVmReceivers contractNodes
  let outcomes := sourceNodes.flatMap fun (path, nodes) =>
    nodes.toList.filterMap fun node =>
        if optionalString node "nodeType" == some "ContractDefinition" then
          some (decodeContract catalog authenticatedVmReceiverIds output.solc path node)
        else none
  let errors := outcomes.flatMap fun | .error errors => errors | .ok _ => []
  if errors.isEmpty then
    pure { contracts := outcomes.filterMap fun | .ok value => some value | .error _ => none }
  else
    throw (sortDiagnostics errors)

private structure GetterReference where
  declarationId : Nat
  receiver : GetterReceiver
  source : SourceSpan
  deriving Repr, DecidableEq, BEq

private partial def getterReferences : SolidityExpr → List GetterReference
  | .getterCall declarationId receiver arguments _ source =>
      { declarationId, receiver, source } :: arguments.flatMap getterReferences
  | .cast _ inner _ => getterReferences inner
  | .binary _ _ lhs rhs _ _ => getterReferences lhs ++ getterReferences rhs
  | .unary _ inner _ _ => getterReferences inner
  | _ => []

private def resolveContract (decoded : DecodedSolc) (requested : String) :
    Except Diagnostic DecodedContract :=
  let exact := decoded.contracts.filter fun contract => contract.identity == requested
  let byName := decoded.contracts.filter fun contract => contract.name == requested
  match exact, byName with
  | [contract], _ => .ok contract
  | [], [contract] => .ok contract
  | [], [] => .error <| discoveryDiagnostic "FS_DISCOVER_CONTRACT_MISSING"
      s!"No decoded contract matches {requested}"
      "Use a unique contract name or source/path.sol:Contract identity."
  | _, _ => .error <| discoveryDiagnostic "FS_DISCOVER_CONTRACT_AMBIGUOUS"
      s!"Contract name {requested} is ambiguous across decoded sources"
      "Use the full source/path.sol:Contract identity."

private structure StaticTarget where
  receiverDeclarationId : Nat
  selectorDeclarationIds : List Nat := []
  allActions : Bool := false
  statementIndex : Nat := 0
  source : SourceSpan
  deriving Repr

private partial def referencedIdentifier? (node : Json) : Option Nat := do
  if optionalString node "nodeType" == some "Identifier" then
    optionalNat node "referencedDeclaration"
  else if optionalString node "nodeType" == some "FunctionCall" &&
      optionalString node "kind" == some "typeConversion" then
    referencedIdentifier? (← singleArgument? node)
  else
    none

private def selectorArrayLength? (statement : Json) : Option (Nat × Nat) := do
  guard (optionalString statement "nodeType" == some "VariableDeclarationStatement")
  let declarations ← (statement.getObjVal? "declarations" >>= Json.getArr?).toOption
  let declaration ← match declarations.toList with | [declaration] => some declaration | _ => none
  let arrayId ← optionalNat declaration "id"
  let initialValue ← (statement.getObjVal? "initialValue").toOption
  let lengthNode ← singleArgument? initialValue
  let lengthText ← optionalString lengthNode "value"
  let length ← lengthText.toNat?
  pure (arrayId, length)

private def selectorAssignment? (statement : Json) : Option (Nat × Nat × Nat) := do
  guard (optionalString statement "nodeType" == some "ExpressionStatement")
  let assignment ← (statement.getObjVal? "expression").toOption
  guard (optionalString assignment "nodeType" == some "Assignment")
  guard (optionalString assignment "operator" == some "=")
  let lhs ← (assignment.getObjVal? "leftHandSide").toOption
  guard (optionalString lhs "nodeType" == some "IndexAccess")
  let base ← (lhs.getObjVal? "baseExpression").toOption
  let arrayId ← optionalNat base "referencedDeclaration"
  let indexNode ← (lhs.getObjVal? "indexExpression").toOption
  let indexText ← optionalString indexNode "value"
  let index ← indexText.toNat?
  let rhs ← (assignment.getObjVal? "rightHandSide").toOption
  guard (optionalString rhs "nodeType" == some "MemberAccess")
  guard (optionalString rhs "memberName" == some "selector")
  let selectedFunction ← (rhs.getObjVal? "expression").toOption
  let declarationId ← optionalNat selectedFunction "referencedDeclaration"
  pure (arrayId, index, declarationId)

private def registrationCall? (statement : Json) : Option (String × Json) := do
  guard (optionalString statement "nodeType" == some "ExpressionStatement")
  let call ← (statement.getObjVal? "expression").toOption
  guard (optionalString call "nodeType" == some "FunctionCall")
  let name ← callName? call
  guard (name == "targetContract" || name == "targetSelector")
  pure (name, call)

private partial def containsRegistrationCall : Json → Bool
  | value@(.obj members) =>
      callName? value == some "targetContract" || callName? value == some "targetSelector" ||
        members.toList.any fun (_, child) => containsRegistrationCall child
  | .arr values => values.any containsRegistrationCall
  | _ => false

private partial def assignedDeclarations : Json → List Nat
  | value@(.obj members) =>
      let own := if optionalString value "nodeType" == some "Assignment" then
          match (value.getObjVal? "leftHandSide").toOption.bind referencedIdentifier? with
          | some declarationId => [declarationId]
          | none => []
        else []
      own ++ members.toList.flatMap fun (_, child) => assignedDeclarations child
  | .arr values => values.toList.flatMap assignedDeclarations
  | _ => []

private def parseTargetContract (source : SourceSpan) (statementIndex : Nat) (call : Json) :
    Except Diagnostic StaticTarget := do
  let argument ← match singleArgument? call with
    | some argument => pure argument
    | none => throw <| (discoveryDiagnostic "FS_DISCOVER_SETUP_DYNAMIC"
        "targetContract must have exactly one statically named address argument"
        "Call targetContract(address(stateVariable)) directly in setUp()."
        (source := some source))
  let receiverDeclarationId ← match referencedIdentifier? argument with
    | some declarationId => pure declarationId
    | none => throw <| (discoveryDiagnostic "FS_DISCOVER_SETUP_DYNAMIC"
        "targetContract address is not derived from one statically named state variable"
        "Assign the deployed contract to a state variable and register address(variable) directly."
        (source := some source))
  pure { receiverDeclarationId, allActions := true, statementIndex, source }

private def parseTargetSelector (source : SourceSpan) (statementIndex : Nat)
    (selectorArrayLengths : List (Nat × Nat)) (selectorAssignments : List (Nat × Nat × Nat))
    (call : Json) : Except Diagnostic StaticTarget := do
  let descriptor ← match singleArgument? call with
    | some value => pure value
    | none => throw <| (discoveryDiagnostic "FS_DISCOVER_SETUP_DYNAMIC"
        "targetSelector must have exactly one FuzzSelector constructor argument"
        "Construct FuzzSelector(address(stateVariable), selectors) directly in setUp()."
        (source := some source))
  if optionalString descriptor "nodeType" != some "FunctionCall" then
    throw <| (discoveryDiagnostic "FS_DISCOVER_SETUP_DYNAMIC"
      "targetSelector argument is not a static FuzzSelector constructor"
      "Construct FuzzSelector(address(stateVariable), selectors) directly in setUp()."
      (source := some source))
  if optionalString descriptor "kind" != some "structConstructorCall" then
    throw <| (discoveryDiagnostic "FS_DISCOVER_SETUP_DYNAMIC"
      "targetSelector argument is not a direct FuzzSelector struct constructor"
      "Construct FuzzSelector({addr: address(variable), selectors: selectors}) directly in setUp()."
      (source := some source))
  let arguments ← requiredArray descriptor "arguments"
  let (addressNode, selectorsNode) ← match arguments.toList with
    | [addressNode, selectorsNode] => pure (addressNode, selectorsNode)
    | _ => throw <| (discoveryDiagnostic "FS_DISCOVER_SETUP_DYNAMIC"
        "FuzzSelector does not contain exactly an address and selector array"
        "Use FuzzSelector({addr: address(variable), selectors: selectors})."
        (source := some source))
  let receiverDeclarationId ← match referencedIdentifier? addressNode with
    | some declarationId => pure declarationId
    | none => throw <| (discoveryDiagnostic "FS_DISCOVER_SETUP_DYNAMIC"
        "targetSelector address is not derived from one statically named state variable"
        "Use address(stateVariable) as the FuzzSelector addr."
        (source := some source))
  let selectorArrayId ← match optionalNat selectorsNode "referencedDeclaration" with
    | some declarationId => pure declarationId
    | none => throw <| (discoveryDiagnostic "FS_DISCOVER_SETUP_DYNAMIC"
        "targetSelector selectors are not a statically assigned local array"
        "Assign Contract.function.selector constants to one local bytes4[] array."
        (source := some source))
  let selectorArrayLength ← match selectorArrayLengths.find? (·.1 == selectorArrayId) with
    | some (_, length) => pure length
    | none => throw <| (discoveryDiagnostic "FS_DISCOVER_SETUP_DYNAMIC"
        "targetSelector's selector array does not have a static literal length"
        "Construct the local bytes4[] with one literal length before assigning selectors."
        (source := some source))
  let assignments := selectorAssignments.filter fun (arrayId, _, _) => arrayId == selectorArrayId
  let assignedIndices := assignments.map (·.2.1)
  let expectedIndices := List.range selectorArrayLength
  if assignments.length != assignedIndices.eraseDups.length ||
      assignedIndices.mergeSort (· < ·) != expectedIndices then
    throw <| (discoveryDiagnostic "FS_DISCOVER_SETUP_DYNAMIC"
      "targetSelector's selector array is not assigned exactly once at every static index"
      "Assign one Contract.function.selector constant to each index of the literal-sized local array."
      (source := some source))
  let selectorDeclarationIds := assignments.mergeSort (fun lhs rhs => lhs.2.1 < rhs.2.1) |>.map (·.2.2)
  if selectorDeclarationIds.isEmpty then
    throw <| (discoveryDiagnostic "FS_DISCOVER_SETUP_DYNAMIC"
      "targetSelector's selector array has no statically recognized function selectors"
      "Populate the local bytes4[] with Contract.function.selector constants before registration."
      (source := some source))
  pure { receiverDeclarationId, selectorDeclarationIds, statementIndex, source }

private def staticTargets (harness : DecodedContract) : Except (List Diagnostic) (List StaticTarget) := do
  let setupFunctions := harness.functions.filter (·.name == "setUp")
  let setup ← match setupFunctions with
    | [setup] => pure setup
    | [] => throw [discoveryDiagnostic "FS_DISCOVER_SETUP_MISSING"
        s!"{harness.identity} has no setUp() function with static target registration"
        "Add setUp() and call targetContract or targetSelector for each handler instance."
        (source := some harness.source)]
    | _ => throw [discoveryDiagnostic "FS_DISCOVER_SETUP_AMBIGUOUS"
        s!"{harness.identity} defines multiple setUp functions"
        "Keep one zero-argument setUp() function with direct target registrations."
        (source := some harness.source)]
  let body ← match setup.setupBody with
    | some encoded => match Json.parse encoded with
      | .ok body => pure body
      | .error error => throw [discoveryDiagnostic "FS_DISCOVER_SETUP_DECODE"
          s!"Could not decode retained setUp() AST: {error}"
          "Regenerate the typed AST with the pinned compiler."
          (source := some setup.source)]
    | none => throw [discoveryDiagnostic "FS_DISCOVER_SETUP_MISSING"
        "setUp() has no concrete function body"
        "Define a concrete setUp() function with direct target registrations."
        (source := some setup.source)]
  let statements ← match requiredArray body "statements" with
    | .ok statements => pure statements.toList
    | .error error => throw [error]
  let indexedStatements := List.range statements.length |>.filterMap fun index =>
    statements[index]?.map fun statement => (index, statement)
  let outcomes := indexedStatements.filterMap fun (statementIndex, statement) =>
    match registrationCall? statement with
    | some ("targetContract", call) =>
        some (parseTargetContract setup.source statementIndex call)
    | some ("targetSelector", call) =>
        let priorStatements := statements.take statementIndex
        let selectorArrayLengths := priorStatements.filterMap selectorArrayLength?
        let selectorAssignments := priorStatements.filterMap selectorAssignment?
        some (parseTargetSelector setup.source statementIndex selectorArrayLengths
          selectorAssignments call)
    | some _ => none
    | none => if containsRegistrationCall statement then
        some (.error <| discoveryDiagnostic "FS_DISCOVER_SETUP_DYNAMIC"
          "Target registration is nested, conditional, delegated, or otherwise not statically decidable"
          "Place direct targetContract/targetSelector calls at the top level of setUp()."
          (source := some setup.source))
      else none
  let registrations := outcomes.filterMap fun | .ok value => some value | .error _ => none
  let mutationDiagnostics := registrations.filterMap fun registration =>
    let laterStatements := statements.drop (registration.statementIndex + 1)
    if laterStatements.any fun statement =>
        (assignedDeclarations statement).contains registration.receiverDeclarationId then
      some <| discoveryDiagnostic "FS_DISCOVER_SETUP_DYNAMIC"
        s!"Registered target declaration {registration.receiverDeclarationId} is reassigned after registration"
        "Assign the target state variable before its direct registration and never replace it afterward."
        (source := some setup.source)
    else none
  let errors := outcomes.filterMap (fun | .error error => some error | .ok _ => none) ++
    mutationDiagnostics
  if !errors.isEmpty then throw (sortDiagnostics errors)
  if registrations.isEmpty then
    throw [discoveryDiagnostic "FS_DISCOVER_SETUP_MISSING"
      "setUp() contains no statically recognized targetContract or targetSelector registration"
      "Register every handler instance directly in setUp()."
      (source := some setup.source)]
  pure <| registrations.map (·.receiverDeclarationId) |>.eraseDups |>.map fun receiverId =>
    let instances := registrations.filter (·.receiverDeclarationId == receiverId)
    {
      receiverDeclarationId := receiverId
      selectorDeclarationIds := instances.flatMap (·.selectorDeclarationIds) |>.eraseDups
      allActions := instances.any (·.allActions)
      statementIndex := instances.map (·.statementIndex) |>.foldl min statements.length
      source := match instances with
        | first :: _ => first.source
        | [] => harness.source
    }

private def abiScalarType (entry : AbiFunction) : Option SolidityType :=
  match entry.outputs with
  | [{ typeName }] =>
      match decodeTypeString typeName with
      | .uint width => some (.uint width)
      | .bool => some .bool
      | _ => none
  | _ => none

private def selectableInvariant (fn : DecodedFunction) : Bool :=
  fn.name.startsWith "invariant_" &&
    (fn.visibility == "public" || fn.visibility == "external") &&
    fn.parameterCount == 0

private def getterForDeclaration? (contracts : List DecodedContract) (declarationId : Nat)
    (receiver : GetterReceiver) (receiverIdentity : String) :
    Option GetterBinding := do
  let contract ← contracts.find? fun contract =>
    contract.abi.any fun entry => entry.declarationId == some declarationId
  let entry ← contract.abi.find? fun entry => entry.declarationId == some declarationId
  guard (entry.inputs.isEmpty && (entry.stateMutability == "view" || entry.stateMutability == "pure"))
  let returnType ← abiScalarType entry
  pure {
    declarationId := declarationId
    receiverDeclarationId := match receiver with
      | .declaration receiverDeclarationId => some receiverDeclarationId
      | _ => none
    receiverIdentity
    signature := entry.signature
    returnType := returnType
    source := entry.source
  }

private structure StaticSelection where
  actions : List SelectedSurface
  receiverIdentities : List (Nat × String)
  targetContracts : List DecodedContract
  diagnostics : List Diagnostic

private def contractNameOfVariable? (targetVariable : DecodedVariable) : Option String :=
  if targetVariable.typeString.startsWith "contract " then
    some (targetVariable.typeString.drop 9).toString
  else
    none

private def selectStaticTargets (decoded : DecodedSolc) (harness : DecodedContract)
    (request : DiscoveryRequest) (requestedTargets : List DecodedContract) : StaticSelection :=
  match staticTargets harness with
  | .error diagnostics => { actions := [], receiverIdentities := [], targetContracts := [], diagnostics }
  | .ok registrations =>
      let outcomes : List (Except Diagnostic (StaticTarget × DecodedVariable × DecodedContract)) :=
        registrations.map fun registration => do
          let targetVariable ← match harness.variables.find? (·.declarationId == registration.receiverDeclarationId) with
            | some targetVariable => pure targetVariable
            | none => throw <| (discoveryDiagnostic "FS_DISCOVER_SETUP_TARGET_MISSING"
                s!"Static target declaration {registration.receiverDeclarationId} is not a harness state variable"
                "Register address(contractStateVariable) directly in setUp()."
                (source := some registration.source))
          let contractName ← match contractNameOfVariable? targetVariable with
            | some contractName => pure contractName
            | none => throw <| (discoveryDiagnostic "FS_DISCOVER_SETUP_TARGET_TYPE"
                s!"Static target {targetVariable.name} has non-contract type {targetVariable.typeString}"
                "Use a state variable with a concrete contract type."
                (source := some targetVariable.source))
          let contract ← resolveContract decoded contractName
          pure (registration, targetVariable, contract)
      let outcomeDiagnostics := outcomes.filterMap fun | .error error => some error | .ok _ => none
      let resolved := outcomes.filterMap fun | .ok value => some value | .error _ => none
      let resolvedContractIds := resolved.map (·.2.2.identity) |>.eraseDups
      let requestedContractIds := requestedTargets.map (·.identity) |>.eraseDups
      let reconciliationDiagnostics :=
        (resolvedContractIds.filterMap fun identity => if requestedContractIds.contains identity then none else
          some <| discoveryDiagnostic "FS_DISCOVER_SETUP_TARGET_UNSELECTED"
            s!"setUp() registers target contract {identity}, but it is absent from --target-contract"
            "Pass every statically registered target contract to --target-contract.") ++
        (requestedContractIds.filterMap fun identity => if resolvedContractIds.contains identity then none else
          some <| discoveryDiagnostic "FS_DISCOVER_SETUP_TARGET_UNREGISTERED"
            s!"--target-contract selects {identity}, but setUp() does not statically register it"
            "Register the target instance in setUp() or remove the explicit selection.")
      let actionOutcomes := resolved.flatMap fun (registration, targetVariable, contract) =>
        let receiverIdentity := harness.identity ++ "." ++ targetVariable.name
        let candidates := contract.abi.filter fun entry =>
          entry.stateMutability != "view" && entry.stateMutability != "pure"
        if registration.allActions then
          candidates.map fun function => Except.ok ({ role := .action, receiverIdentity, function } : SelectedSurface)
        else
          registration.selectorDeclarationIds.map fun declarationId =>
            match candidates.find? (·.declarationId == some declarationId) with
            | some function => Except.ok ({ role := .action, receiverIdentity, function } : SelectedSurface)
            | none => Except.error <| (discoveryDiagnostic "FS_DISCOVER_SETUP_SELECTOR_MISSING"
                s!"Static selector declaration {declarationId} is not a non-view action of {contract.identity}"
                "Use Contract.function.selector for a non-view ABI function of the registered target."
                (source := some registration.source))
      let actionDiagnostics := actionOutcomes.filterMap fun | .error error => some error | .ok _ => none
      let decodedActions := actionOutcomes.filterMap fun | .ok action => some action | .error _ => none
      let actions := decodedActions.mergeSort (fun lhs rhs => lhs.runtimeKey < rhs.runtimeKey)
        |>.foldl (fun unique action =>
          if unique.any (·.runtimeKey == action.runtimeKey) then unique else unique.concat action) []
      let staticSignatures := actions.map (·.function.signature) |>.eraseDups.mergeSort
      let requestedSignatures := request.targetSelectors.eraseDups.mergeSort
      let selectorDiagnostics := if requestedSignatures.isEmpty || requestedSignatures == staticSignatures then [] else
        [discoveryDiagnostic "FS_DISCOVER_SETUP_SELECTOR_MISMATCH"
          s!"Explicit target selectors {requestedSignatures} do not equal statically registered selectors {staticSignatures}"
          "Remove --target-selector or make it exactly match the actions registered in setUp()."]
      {
        actions
        receiverIdentities := resolved.map fun (_, targetVariable, _) =>
          (targetVariable.declarationId, harness.identity ++ "." ++ targetVariable.name)
        targetContracts := resolved.map (·.2.2) |>.foldl (fun unique contract =>
          if unique.any (·.identity == contract.identity) then unique else unique.concat contract) []
        diagnostics := sortDiagnostics <| outcomeDiagnostics ++ reconciliationDiagnostics ++
          actionDiagnostics ++ selectorDiagnostics
      }

/-- Discover all selected invariants, every referenced zero-argument scalar
getter, and every ABI-visible non-view action of each explicit handler/actor
contract.  Missing items are reported; selected actions are never filtered by
the model or silently omitted. -/
def discoverImport (decoded : DecodedSolc) (request : DiscoveryRequest) : DiscoveredImport :=
  let harnessResult := resolveContract decoded request.invariantContract
  let targetResults := request.targetContracts.mergeSort (· < ·) |>.eraseDups |>.map
    (resolveContract decoded)
  let resolutionDiagnostics :=
    (match harnessResult with | .error error => [error] | .ok _ => []) ++
    (targetResults.filterMap fun | .error error => some error | .ok _ => none)
  let invariantFunctions : List DecodedFunction := match harnessResult with
    | .error _ => []
    | .ok harness => harness.functions.filter fun fn => fn.name.startsWith "invariant_"
  let invalidInvariantDiagnostics := invariantFunctions.filterMap fun fn =>
    if fn.modifierCount > 0 then
      some <| discoveryDiagnostic "FS_DISCOVER_INVARIANT_MODIFIER"
        s!"{fn.name} has {fn.modifierCount} modifier invocation(s), whose effects are outside FoundrySpec V1"
        "Inline the modifier checks/effects into supported invariant statements or remove the modifier."
        (source := some fn.source)
    else if selectableInvariant fn then none else
      some <| discoveryDiagnostic "FS_DISCOVER_INVARIANT_SIGNATURE"
        s!"{fn.name} is not a public/external zero-argument Forge invariant"
        "Use an invariant_* function with public or external visibility and no parameters."
        (source := some fn.source)
  let invariants : List SolidityInvariant := invariantFunctions.filterMap fun fn =>
    if selectableInvariant fn && fn.modifierCount == 0 then fn.invariant else none
  let targets := targetResults.filterMap fun | .ok contract => some contract | .error _ => none
  let emptyStaticSelection : StaticSelection := {
    actions := [], receiverIdentities := [], targetContracts := [], diagnostics := []
  }
  let staticSelection := if request.enforceStaticTargets then
    match harnessResult with
    | .ok harness => selectStaticTargets decoded harness request targets
    | .error _ => emptyStaticSelection
  else emptyStaticSelection
  let selectedTargetContracts := if request.enforceStaticTargets then staticSelection.targetContracts else targets
  let getterContracts := (match harnessResult with | .ok harness => [harness] | .error _ => []) ++
    selectedTargetContracts
  let explicitActions := targets.flatMap fun contract =>
    contract.abi.filterMap fun entry =>
      if entry.stateMutability != "view" && entry.stateMutability != "pure" then
        some ({
          role := .action
          receiverIdentity := contract.identity ++ ".explicit"
          function := entry
        } : SelectedSurface)
      else none
  let selectors := request.targetSelectors.mergeSort (· < ·) |>.eraseDups
  let explicitSelectorDiagnostics := selectors.filterMap fun selector =>
    if explicitActions.any (·.function.signature == selector) then none else
      some <| discoveryDiagnostic "FS_DISCOVER_TARGET_SELECTOR_MISSING"
        s!"Static target selector {selector} is absent from the selected target contracts"
        "Use an exact canonical Solidity ABI signature from a selected target contract."
  let selectedActions := if request.enforceStaticTargets then staticSelection.actions
    else if selectors.isEmpty then explicitActions else
      explicitActions.filter fun action => selectors.contains action.function.signature
  let actionInputDiagnostics := selectedActions.filterMap fun action =>
    let unsupportedTypes := action.function.inputs.filterMap fun input =>
      if input.typeName == "uint256" then none else some input.typeName
    if unsupportedTypes.isEmpty then none else
      some <| discoveryDiagnostic "FS_DISCOVER_ACTION_INPUT_UNSUPPORTED"
        s!"Selected action {action.runtimeKey} has unsupported ABI input type(s): {String.intercalate ", " unsupportedTypes}"
        "V1 handlers accept only uint256 ABI inputs; narrow the selected target selectors or expose a uint256-only wrapper."
        (source := some action.function.source)
  let references : List GetterReference := invariants.flatMap fun invariant =>
    invariant.boundaries.flatMap fun boundary => getterReferences boundary.condition
    |>.eraseDups
  let unsupportedReceiverDiagnostics := references.filterMap fun reference =>
    match reference.receiver with
    | .unsupported nodeType =>
      some <| discoveryDiagnostic "FS_DISCOVER_GETTER_RECEIVER_UNSUPPORTED"
        s!"Getter declaration {reference.declarationId} uses dynamic receiver node {nodeType}"
        "Use a direct getter or one statically named target-contract instance."
        (source := some reference.source)
    | .direct => none
    | .declaration _ => none
  let resolvableReferences := references.filter fun reference => match reference.receiver with
    | .unsupported _ => false
    | _ => true
  let getterOutcomes : List (Except Diagnostic GetterBinding) := resolvableReferences.map fun reference =>
    let receiverIdentity? := match reference.receiver with
      | .direct => harnessResult.toOption.map fun harness => harness.identity ++ ".self"
      | .declaration receiverId =>
          if request.enforceStaticTargets then
            staticSelection.receiverIdentities.find? (·.1 == receiverId) |>.map (·.2)
          else
            harnessResult.toOption.bind fun harness =>
              some <| (harness.variables.find? (·.declarationId == receiverId) |>.map fun targetVariable =>
                harness.identity ++ "." ++ targetVariable.name).getD
                  (harness.identity ++ s!".declaration{receiverId}")
      | .unsupported _ => none
    match receiverIdentity? with
    | none => Except.error <| discoveryDiagnostic "FS_DISCOVER_GETTER_RECEIVER_UNREGISTERED"
        s!"Getter declaration {reference.declarationId} is called through an unregistered receiver"
        "Register the concrete target instance directly in setUp()."
        (source := some reference.source)
    | some receiverIdentity =>
      match getterForDeclaration? getterContracts reference.declarationId reference.receiver receiverIdentity with
      | some getter => Except.ok getter
      | none => Except.error <| discoveryDiagnostic "FS_DISCOVER_GETTER_MISSING"
          s!"Referenced declaration {reference.declarationId} is not a selected zero-argument scalar ABI getter"
          "Expose the getter as view/pure with one supported scalar output and include its ABI."
          (source := some reference.source)
  let getterBindings := getterOutcomes.filterMap fun
    | .ok getter => some getter
    | .error _ => none
  let invariantDiagnostics := invalidInvariantDiagnostics ++
    if !invariantFunctions.isEmpty || (match harnessResult with | .error _ => true | .ok _ => false) then [] else
      [discoveryDiagnostic "FS_DISCOVER_INVARIANT_MISSING"
        s!"Contract {request.invariantContract} has no selectable invariant_* function"
        "Add at least one public/external zero-argument invariant_* function."]
  {
    invariants := invariants.mergeSort fun lhs rhs => lhs.name < rhs.name
    getters := getterBindings.mergeSort fun lhs rhs => lhs.runtimeKey < rhs.runtimeKey
    actions := selectedActions.mergeSort fun lhs rhs => lhs.runtimeKey < rhs.runtimeKey
    diagnostics := sortDiagnostics <| resolutionDiagnostics ++
      (if request.enforceStaticTargets then staticSelection.diagnostics else explicitSelectorDiagnostics) ++
      actionInputDiagnostics ++ invariantDiagnostics ++ unsupportedReceiverDiagnostics ++
      getterOutcomes.filterMap fun | .error error => some error | .ok _ => none
  }

end Compiler.FoundrySpec
