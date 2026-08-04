# Architecture and trust boundary

`foundry-to-lean` is a source-only importer. It never consumes EVM bytecode and never turns a Foundry test result into a theorem. It converts a deliberately small Solidity invariant language into typed Lean data, links every selected ABI surface to a canonical Verity `CompilationModel`, and emits proof obligations for a user-owned model.

```mermaid
flowchart LR
    ForgeConfig --> EffectiveProfileGate
    ExplicitSoliditySources --> PinnedSolc
    EffectiveProfileGate --> TypedAstAbiSpans
    PinnedSolc --> TypedAstAbiSpans
    TypedAstAbiSpans --> Discovery
    Discovery --> TypedV1Lowering
    ConsumerCompilationModel --> ExactLinkage
    TypedV1Lowering --> ExactLinkage
    ExactLinkage --> DeterministicReport
    ExactLinkage --> AtomicLeanEmitter
    AtomicLeanEmitter --> UserOwnedProofs
```

## Soundness boundary

The importer establishes and checks:

1. Tool identity: exact `solc 0.8.33+commit.64118f21` and `forge 1.5.0` strings.
2. Effective configuration: `invariant.fail_on_revert` must be `true`; compilation settings forwarded to standard JSON include remappings, EVM version, optimizer settings, and `viaIR` when present.
3. Source identity: only explicitly supplied project-relative files are compiled. Their bytes are read through `openat` beneath an opened trusted-root descriptor with symlinks refused, and every AST span is decoded against those exact UTF-8 bytes.
4. Discovery identity: invariants are public/external zero-argument `invariant_*` functions without modifiers. Direct top-level `setUp()` target registrations are decoded statically; dynamic registration fails closed. Getters and actions retain source-level target-instance identity, so equal ABI declarations on different instances remain distinct. Unregistered/dynamic receivers and actions with non-`uint256` inputs fail closed.
5. Lowering: only the V1 table in the README is accepted. Unsupported syntax produces a stable diagnostic and blocks output.
6. ABI linkage: getter/action parameter types, return types, mutability, selectors, and canonical signatures must exactly match the consumer `CompilationModel`.
7. Runtime conventions: only safe consumer definitions are evaluated; the module must provide `foundryInitial`, `foundryModel`, and exactly the selected `foundryHandlers`, including ABI arity.
8. Emission: diagnostics block generation; generated identifiers encode Solidity names injectively; output is walked from the opened project-root descriptor without following symlinks; temporary files are opened exclusively and synchronized; the destination is replaced with descriptor-relative `renameat`; and `check` never writes.

Consumer module and environment-extension initializers are not executed, and unsafe model/convention declarations are rejected before evaluation. The safe consumer definitions remain part of the trusted proof/model boundary. The user remains responsible for proving that the consumer model corresponds to the deployed Solidity setup and handler semantics. Generated files define logical obligations; they do not insert proofs, `sorry`, or project-owned axioms. Reverts remain explicit `ContractResult` values. The generic finite-trace theorem requires both successful-step preservation and rollback preservation, and the fail-on-revert theorem additionally requires non-reversion.

## Package boundary

Production Lean code depends on the public Verity repository pinned in `lakefile.lean`. Tests and fixture contracts are local modules and are rejected as production imports by `scripts/check_boundaries.py`; the same check requires every CI action to use an immutable commit SHA. CI downloads checksum-pinned solc and Foundry artifacts, and Mermaid validation uses an integrity-pinned npm lockfile. The executable dynamically loads an already-built consumer module from its authoritative Lake build root and dependency roots; it does not patch or copy the consumer project or search the bridge's current project as a fallback.
