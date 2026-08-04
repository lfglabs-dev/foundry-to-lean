# foundry-to-lean

A standalone, source-only bridge from Foundry invariant suites to typed Lean proof obligations for Verity models.

The production importer is a native Lean executable. It reads the effective Forge profile, invokes pinned `solc` standard JSON for typed AST/ABI/source spans, lowers the supported invariant subset into `FoundrySpecIR V1`, links every selected getter and action to a consumer `CompilationModel`, and atomically emits deterministic Lean. It does not consume bytecode, trust Forge test outcomes as proofs, or generate proof placeholders.

```mermaid
flowchart LR
  FoundrySources --> PinnedSolcAST
  PinnedSolcAST --> TypedV1Lowering
  TypedV1Lowering --> ExactModelLinkage
  ExactModelLinkage --> GeneratedLeanObligations
  GeneratedLeanObligations --> UserOwnedProofs
```

## 60-second quickstart

Prerequisites on `PATH`:

- Lean `v4.31.0` through `elan`
- `solc 0.8.33+commit.64118f21`
- `forge 1.5.0`

```bash
git clone https://github.com/lfglabs-dev/foundry-to-lean.git
cd foundry-to-lean
lake build verity-foundry FoundryToLean.Fixture

./.lake/build/bin/verity-foundry inspect \
  --root FoundryToLean/Compiler/fixtures \
  --source InvariantHarness.sol \
  --invariant-contract Harness \
  --target-contract Target

./.lake/build/bin/verity-foundry import \
  --root FoundryToLean/Compiler/fixtures \
  --source InvariantHarness.sol \
  --invariant-contract Harness \
  --target-contract Target \
  --model FoundryToLean.Fixture \
  --lean-project . \
  --out-dir FoundryToLean/FixtureGenerated

lake build FoundryToLean.FixtureGenerated.Proofs
```

The fixture proves initial-state validity, preservation for two parameterized handlers, non-reversion, and rollback semantics without `sorry` or project-defined axioms.

## Worked example: Balancer ReClamm rounding

[`examples/balancer-reclamm/`](examples/balancer-reclamm/) carries one bounded exact-in A to B quote from Foundry source through deterministic generated obligations and user-owned Lean proofs. It is adapted from the pinned upstream Verity ReClamm swap-rounding benchmark and includes a mutation regression showing that changing `>=` to `>` invalidates the committed generated artifact.

```bash
make example-balancer-reclamm
```

The example deliberately covers only the benchmark's fixed-virtual-balance round-down argument. It does not claim production ReClamm or Balancer Vault equivalence and is not a verification of Balancer PR #1665.

## Commands

All commands compile only the repeated `--source` values under `--root`.

- `inspect`: decode, discover, and lower without a Lean model; prints deterministic JSON.
- `report`: link against a model and print a deterministic human-readable report.
- `import`: link, validate runtime conventions, then atomically write `FoundryGenerated.lean`.
- `check`: regenerate in memory and fail if the existing artifact differs; never writes.

Common selection flags:

```text
--invariant-contract <Contract|path.sol:Contract>
--target-contract <Contract|path.sol:Contract>     repeatable
--target-selector <canonical ABI signature>        repeatable
```

`setUp()` is the static selection boundary. V1 recognizes direct top-level `targetContract(address(stateVariable))` calls and literal-sized `targetSelector` arrays populated exactly once at every index with `Contract.function.selector` constants. Dynamic, nested, conditional, delegated, incomplete, or unregistered target selection fails closed. `--target-contract` must exactly cover the statically registered contract types; optional `--target-selector` values must exactly match the statically discovered action set. Each selected action and getter carries a source-level target-instance key such as `test/CounterInvariant.t.sol:CounterInvariant.counter`, so equal ABI signatures on different instances remain distinct through lowering, linkage, reporting, and runtime lookup.

## External Lean project

Build the consumer project first. Its model module must define a canonical `spec : Compiler.CompilationModel.CompilationModel`. In the same namespace (or the explicit `--namespace`), it must also define:

```text
foundryInitial : Verity.ContractState
foundryModel : Verity.FoundrySpec.Model
foundryHandlers : Verity.FoundrySpec.Handlers
```

`CompilationModel` functions retain canonical ABI signatures. Runtime `foundryModel` getter and `foundryHandlers` `abiSignature` fields instead use the importer's qualified receiver key `<harness-source>:<Harness>.<state-variable>::<canonical-signature>` so two deployed instances with the same ABI cannot collapse into one convention.

Then run from this repository:

```bash
lake build verity-foundry

./.lake/build/bin/verity-foundry report \
  --root /path/to/foundry-project \
  --source test/CounterInvariant.t.sol \
  --source src/Counter.sol \
  --invariant-contract test/CounterInvariant.t.sol:CounterInvariant \
  --target-contract src/Counter.sol:Counter \
  --model MyProject.CounterModel \
  --lean-project /path/to/lean-consumer

./.lake/build/bin/verity-foundry import \
  --root /path/to/foundry-project \
  --source test/CounterInvariant.t.sol \
  --source src/Counter.sol \
  --invariant-contract test/CounterInvariant.t.sol:CounterInvariant \
  --target-contract src/Counter.sol:Counter \
  --model MyProject.CounterModel \
  --lean-project /path/to/lean-consumer \
  --out-dir MyProject/Counter/FoundryGenerated
```

A relative `--out-dir` is required and is resolved under the canonical `--lean-project` root (or the current project root when omitted). Source reads and output writes walk from an opened trusted-root descriptor with `openat`/`mkdirat` and `O_NOFOLLOW`; output uses exclusive temporary creation, `fsync`, and descriptor-relative atomic `renameat`. Parent traversal and symlink races therefore fail closed instead of escaping the trusted root. When `--lean-project` is explicit, its built module and dependency roots are authoritative; the import does not fall back to the bridge process's current project. It loads constant data without running module initializers or environment-extension initializers. User-owned proof modules are never modified.

## Supported Solidity subset: FoundrySpecIR V1

| Surface | Accepted |
|---|---|
| Invariant entry | Directly declared `public` or `external`, zero-argument `invariant_*` function, no modifiers |
| Boundaries | Built-in `assert(bool)`, built-in `require(bool)` or `require(bool, <string literal>)`, canonical `vm.assume(bool)`, return-expression observation, `unchecked { ... }` |
| Scalars | `bool`; `uint8`, `uint16`, `uint32`, `uint64`, `uint128`, `uint256`; non-negative integer literals |
| Reads | Direct/self getter or getter through one statically named receiver; zero arguments; one supported scalar ABI output; `view` or `pure` |
| Actions | Non-view ABI functions whose every input is exactly `uint256`; zero-input actions are allowed |
| Casts | Explicit casts among supported unsigned widths |
| Arithmetic | `+`, `-`, `*` with checked or wrapping mode; `/`, `%`; Solidity-width overflow, underflow, and division-by-zero behavior |
| Comparison | `==`, `!=`, `<`, `<=`, `>`, `>=` over compatible supported scalar types |
| Boolean | `!`, short-circuit `&&`, short-circuit `||` |
| Return value | Evaluated for reversion/unsupported effects, but its boolean value is ignored exactly as by Forge invariant execution |

## Rejected fail-closed

| Surface | Why V1 rejects it |
|---|---|
| Modifier-bearing or inherited-only invariants | Modifier/inheritance effects are not reconstructed from the selected function body |
| Dynamic getter receivers such as `resolveTarget().count()` | Runtime instance identity cannot be linked to one Lean getter convention |
| Receiver absent from static `setUp()` target registration | The runtime target instance cannot be linked to one Lean convention |
| A getter declared outside the harness and selected target contracts | Prevents unselected contract state from entering the model linkage |
| Dynamic, nested, delegated, conditional, or incomplete `setUp()` registration | The exact Foundry action instance/selector set is not statically decidable |
| Selected action with any non-`uint256` ABI input | `Handler.run` receives only `List Uint256`, so other ABI types have no sound V1 runtime representation |
| Getter arguments or non-scalar/multi-return getters | No V1 runtime-model representation |
| Signed integers, addresses, bytes, strings, arrays, tuples, mappings | Not represented by the V1 typed expression language |
| Branches, loops, assignments, mutation, arbitrary calls, assembly, `try/catch` | Not represented by V1 statement semantics |
| User-defined functions named `assert`, `require`, or `assume` | Only Solidity built-ins and the canonical `vm.assume` receiver shape are boundaries |
| Ambiguous literal typing or out-of-range narrow literals | Width cannot be preserved soundly |
| `invariant.fail_on_revert = false` | V1 generated obligations require strict fail-on-revert semantics |
| Tool version drift, malformed AST/ABI/spans, missing model links | Import is pinned and fail-closed |

Every rejection produces a stable structured diagnostic with `stage`, `code`, optional source span, reason, and remedy. Any diagnostic blocks output.

## Generated obligations

For each imported invariant, `FoundryGenerated.lean` defines:

- the typed `FoundrySpecIR` value;
- the logical state invariant;
- an initial-state obligation;
- successful handler preservation obligations;
- non-reversion obligations required by `fail_on_revert = true`;
- rollback preservation obligations over raw `ContractResult` reverts;
- the generic rollback theorem for `Contract.run`-backed handlers.

The generated module contains definitions and reusable theorems only. Proofs of model-specific initial validity, preservation, and non-reversion remain in separate user-owned modules.

## Trust boundary

The consumer owns the correspondence between deployed Solidity and its hand-written Lean model, initial state, and handler transitions. The importer checks canonical ABI names, types, mutability, arity, statically registered receiver identity, and the exact selected handler set, but does not execute `setUp()` or prove EVM-to-model equivalence.

The importer does not run consumer module initializers and rejects unsafe definitions of the explicitly named `spec`, `foundryInitial`, `foundryModel`, and `foundryHandlers` constants with `FS_MODEL_UNSAFE`. Those safe consumer definitions and their logical correspondence to deployed Solidity remain part of the trusted proof/model boundary.

## Repository map

| Path | Purpose |
|---|---|
| `FoundryToLean/Compiler/` | decoder, typed lowering, linkage, reporting, emitter, and Lean regressions |
| `FoundryToLean/Semantics.lean` | executable V1 invariant and trace semantics |
| `FoundryToLean/SecureIO.lean`, `c/secure_io.c` | descriptor-relative, race-resistant source reads and atomic output writes |
| `FoundryToLeanMain.lean` | native CLI |
| `FoundryToLean/Fixture*.lean` | standalone consumer model, generated artifact, and completed proofs |
| `FoundryToLean/Compiler/fixtures/` | positive and fail-closed Solidity/Foundry fixtures |
| `examples/balancer-reclamm/` | pinned ReClamm exact-in Foundry fixture, model adapter, generated obligations, proofs, and mutation check |
| `scripts/` | E2E, trust, package-boundary, axiom, and Mermaid checks |
| `.github/workflows/ci.yml` | clean CI verification |

## Verification

```bash
make check
```

This runs the standalone Lake build, compile-time Lean regression tests, real `solc`/Forge CLI tests, deterministic import/check mutation tests, descriptor/symlink race tests, no-partial-emission tests, Forge fixtures, the Balancer ReClamm worked example, proof compilation, trust-source and axiom audits, package-boundary checks, whitespace checks, and lockfile-pinned Mermaid validation.

See [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) for the architecture and exact trust boundary.
