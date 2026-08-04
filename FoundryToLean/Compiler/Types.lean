import Lean
import Compiler.CompilationModel
import Compiler.Selectors
import FoundryToLean.Semantics

/-!
Compiler-owned types for importing Foundry invariants.  The public target of
lowering is `Verity.FoundrySpec.FoundrySpecIR`; raw solc JSON and compiler
linkage metadata do not cross into the compiler-independent EDSL package.
-/

namespace Compiler.FoundrySpec

open Lean
open Verity.FoundrySpec

inductive Stage where
  | toolchain
  | config
  | decode
  | discover
  | lower
  | link
  | emit
  | report
  deriving Repr, DecidableEq, BEq, Inhabited

def Stage.label : Stage → String
  | .toolchain => "toolchain"
  | .config => "config"
  | .decode => "decode"
  | .discover => "discover"
  | .lower => "lower"
  | .link => "link"
  | .emit => "emit"
  | .report => "report"

structure Diagnostic where
  code : String
  stage : Stage
  source : Option SourceSpan := none
  reason : String
  remedy : String
  deriving Repr, Inhabited

private def sourceKey : Option SourceSpan → String
  | none => ""
  | some span =>
      s!"{span.path}:{span.startLine}:{span.startColumn}:{span.endLine}:{span.endColumn}"

def Diagnostic.key (diagnostic : Diagnostic) : String :=
  diagnostic.stage.label ++ "\u0000" ++ diagnostic.code ++ "\u0000" ++
    sourceKey diagnostic.source ++ "\u0000" ++ diagnostic.reason ++ "\u0000" ++
    diagnostic.remedy

def sortDiagnostics (diagnostics : List Diagnostic) : List Diagnostic :=
  diagnostics.mergeSort fun lhs rhs => lhs.key < rhs.key

inductive SolidityType where
  | bool
  | uint (width : UIntWidth)
  | literalNumber
  | unsupported (description : String)
  deriving Repr, DecidableEq, BEq

/-- Identity of the receiver used for a getter access. V1 supports direct
accesses and one statically named contract instance; dynamic receivers are
retained so discovery can reject them rather than silently erasing identity. -/
inductive GetterReceiver where
  | direct
  | declaration (declarationId : Nat)
  | unsupported (nodeType : String)
  deriving Repr, DecidableEq, BEq

inductive BinaryOperator where
  | add
  | sub
  | mul
  | div
  | mod
  | eq
  | neq
  | lt
  | le
  | gt
  | ge
  | and
  | or
  | unsupported : String → BinaryOperator
  deriving Repr, DecidableEq, BEq

inductive UnaryOperator where
  | not
  | unsupported : String → UnaryOperator
  deriving Repr, DecidableEq, BEq

inductive SolidityExpr where
  | uintLiteral : Nat → Option UIntWidth → SourceSpan → SolidityExpr
  | boolLiteral : Bool → SourceSpan → SolidityExpr
  | getterCall : Nat → GetterReceiver → List SolidityExpr → SolidityType → SourceSpan → SolidityExpr
  | cast : UIntWidth → SolidityExpr → SourceSpan → SolidityExpr
  | binary : BinaryOperator → ArithmeticMode → SolidityExpr → SolidityExpr →
      SolidityType → SourceSpan → SolidityExpr
  | unary : UnaryOperator → SolidityExpr → SolidityType → SourceSpan → SolidityExpr
  | unsupported : String → String → SolidityType → SourceSpan → SolidityExpr
  deriving Repr

def SolidityExpr.source : SolidityExpr → SourceSpan
  | .uintLiteral _ _ source
  | .boolLiteral _ source
  | .getterCall _ _ _ _ source
  | .cast _ _ source
  | .binary _ _ _ _ _ source
  | .unary _ _ _ source
  | .unsupported _ _ _ source => source

inductive BoundaryKind where
  | assert
  | require
  | assume
  | returnValue
  deriving Repr, DecidableEq, BEq

structure SolidityBoundary where
  kind : BoundaryKind
  condition : SolidityExpr
  message : String
  source : SourceSpan
  deriving Repr

structure SolidityInvariant where
  name : String
  source : SourceSpan
  boundaries : List SolidityBoundary
  deriving Repr

structure GetterBinding where
  declarationId : Nat
  /-- Declaration of the concrete receiver expression; `none` means self/direct. -/
  receiverDeclarationId : Option Nat := none
  /-- Stable source-level receiver identity retained through lowering and runtime lookup. -/
  receiverIdentity : String := "direct/self"
  signature : String
  returnType : SolidityType
  source : SourceSpan
  deriving Repr

def GetterBinding.runtimeKey (binding : GetterBinding) : String :=
  binding.receiverIdentity ++ "::" ++ binding.signature

inductive LoweredExpression where
  | uint (width : UIntWidth) (expression : Expr (.uint width)) (getters : List String)
  | bool (expression : Expr .bool) (getters : List String)
  deriving Repr

structure LoweringReport where
  specs : List FoundrySpecIR
  diagnostics : List Diagnostic
  deriving Repr

structure AbiParameter where
  /-- Canonical Solidity ABI type, including tuple expansion and array suffixes. -/
  typeName : String
  deriving Repr, DecidableEq, BEq

structure AbiFunction where
  declarationId : Option Nat := none
  name : String
  inputs : List AbiParameter
  outputs : List AbiParameter
  stateMutability : String
  source : SourceSpan
  deriving Repr

def AbiFunction.signature (fn : AbiFunction) : String :=
  fn.name ++ "(" ++ String.intercalate "," (fn.inputs.map (·.typeName)) ++ ")"

def AbiFunction.selector (fn : AbiFunction) : Nat :=
  Compiler.keccak256_first_4_bytes fn.signature

inductive SurfaceRole where
  | getter
  | action
  deriving Repr, DecidableEq, BEq

def SurfaceRole.label : SurfaceRole → String
  | .getter => "getter"
  | .action => "action"

structure SelectedSurface where
  role : SurfaceRole
  receiverIdentity : String := "direct/self"
  function : AbiFunction
  deriving Repr

def SelectedSurface.runtimeKey (surface : SelectedSurface) : String :=
  surface.receiverIdentity ++ "::" ++ surface.function.signature

structure LinkageResult where
  role : SurfaceRole
  receiverIdentity : String := "direct/self"
  soliditySignature : String
  soliditySelector : Nat
  solidityInputs : List String
  solidityOutputs : List String
  solidityStateMutability : String := ""
  modelSignature : Option String
  modelSelector : Option Nat
  modelStateMutability : Option String := none
  matched : Bool
  diagnosticCode : Option String := none
  deriving Repr

structure LinkageReport where
  modelName : String
  results : List LinkageResult
  diagnostics : List Diagnostic
  deriving Repr

structure InvariantPlan where
  name : String
  source : SourceSpan
  /-- Canonical public IR when lowering succeeded; diagnostics explain `none`. -/
  spec : Option FoundrySpecIR := none
  getterSignatures : List String
  actionSignatures : List String
  linkage : List LinkageResult
  deriving Repr

structure ImportPlan where
  schemaVersion : Nat := 1
  solcVersion : String
  forgeVersion : String
  failOnRevert : Bool
  /-- Forge's effective `[invariant]` table from `forge config --json`. -/
  effectiveInvariantConfig : Json := Json.mkObj []
  invariants : List InvariantPlan
  diagnostics : List Diagnostic

structure SourceInput where
  path : String
  content : String
  deriving Repr

structure EffectiveForgeConfig where
  failOnRevert : Bool
  invariant : Json
  raw : Json

structure ToolchainOutput where
  solcVersion : String
  forgeVersion : String
  sources : List SourceInput
  config : EffectiveForgeConfig
  solc : Json

structure ToolchainRequest where
  root : System.FilePath
  sources : List String
  deriving Repr

structure DecodedFunction where
  declarationId : Nat
  name : String
  visibility : String
  stateMutability : String
  parameterCount : Nat
  modifierCount : Nat
  selectorHex : Option String
  source : SourceSpan
  invariant : Option SolidityInvariant
  /-- Raw setUp body retained only for fail-closed static target registration discovery. -/
  setupBody : Option String := none
  deriving Repr

structure DecodedVariable where
  declarationId : Nat
  name : String
  visibility : String
  variableType : SolidityType
  typeString : String := ""
  source : SourceSpan
  deriving Repr

structure DecodedContract where
  sourcePath : String
  name : String
  source : SourceSpan
  functions : List DecodedFunction
  variables : List DecodedVariable
  abi : List AbiFunction
  deriving Repr

def DecodedContract.identity (contract : DecodedContract) : String :=
  contract.sourcePath ++ ":" ++ contract.name

structure DecodedSolc where
  contracts : List DecodedContract
  deriving Repr

structure DiscoveryRequest where
  invariantContract : String
  targetContracts : List String
  /-- Canonical Solidity signatures from statically configured targetSelector
  calls or the equivalent explicit CLI option. Empty selects every target
  action. -/
  targetSelectors : List String := []
  /-- Production CLI requests must reconcile explicit flags with static setUp registrations. -/
  enforceStaticTargets : Bool := false
  deriving Repr

structure DiscoveredImport where
  invariants : List SolidityInvariant
  getters : List GetterBinding
  actions : List SelectedSurface
  diagnostics : List Diagnostic
  deriving Repr

end Compiler.FoundrySpec
