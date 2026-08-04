# foundry-to-lean

**Turn Foundry invariant tests into Lean proof obligations.**

If you write Solidity invariant tests with Foundry (e.g. `invariant_totalSupplyNeverNegative()`), this tool reads your Solidity source code and generates typed Lean theorems that you can then prove — giving you mathematical certainty that your invariants hold, not just fuzz-test confidence.

The importer is a native Lean executable. It:

1. Reads your Foundry project configuration and Solidity source files
2. Compiles them with a pinned `solc` version to get exact types and source locations
3. Converts the supported invariants into an intermediate representation (`FoundrySpecIR V1`)
4. Links each getter and handler function to your Lean model
5. Generates deterministic Lean proof obligations — without inserting proofs, `sorry`, or axioms

It never runs your tests, never reads bytecode, and never trusts fuzz outcomes as proofs.

```mermaid
flowchart LR
  FoundrySources --> PinnedSolcAST
  PinnedSolcAST --> TypedV1Lowering
  TypedV1Lowering --> ExactModelLinkage
  ExactModelLinkage --> GeneratedLeanObligations
  GeneratedLeanObligations --> UserOwnedProofs
```

## Quick start

**Prerequisites** (must be on your `PATH`):

- [Lean](https://lean-lang.org) `v4.31.0` (via [elan](https://github.com/leanprover/elan))
- `solc 0.8.33+commit.64118f21`
- `forge 1.5.0`

```bash
git clone https://github.com/lfglabs-dev/foundry-to-lean.git
cd foundry-to-lean
lake build verity-foundry FoundryToLean.Fixture
```

**Inspect** what the importer sees in the bundled fixture (no model needed):

```bash
./.lake/build/bin/verity-foundry inspect \
  --root FoundryToLean/Compiler/fixtures \
  --source InvariantHarness.sol \
  --invariant-contract Harness \
  --target-contract Target
```

**Import** the fixture into Lean, generating proof obligations:

```bash
./.lake/build/bin/verity-foundry import \
  --root FoundryToLean/Compiler/fixtures \
  --source InvariantHarness.sol \
  --invariant-contract Harness \
  --target-contract Target \
  --model FoundryToLean.Fixture \
  --lean-project . \
  --out-dir FoundryToLean/FixtureGenerated
```

**Build the proofs:**

```bash
lake build FoundryToLean.FixtureGenerated.Proofs
```

The fixture proves four things without `sorry` or custom axioms:

- The invariant holds in the initial state
- Two parameterized handlers preserve it
- Handlers don't revert
- Rollback semantics are correct

## Worked example: Balancer ReClamm rounding

The [`examples/balancer-reclamm/`](examples/balancer-reclamm/) directory shows a real end-to-end flow: one bounded exact-in swap quote from Foundry source through generated Lean obligations to completed user-owned proofs.

```bash
make example-balancer-reclamm
```

This example covers only the fixed-virtual-balance round-down argument from the upstream Verity benchmark. It does **not** claim equivalence to production Balancer ReClamm or the Balancer Vault, and it is not a verification of Balancer PR #1665.

## Commands

| Command | What it does |
|---|---|
| `inspect` | Decode, discover, and lower without a Lean model. Prints JSON to stdout. |
| `report` | Link against a model and print a human-readable report. |
| `import` | Link, validate, and atomically write `FoundryGenerated.lean`. |
| `check` | Regenerate in memory and fail if the committed artifact differs. Never writes. |

All commands compile only the files you explicitly pass via `--source` under `--root`.

**Common selection flags:**

```text
--invariant-contract <Contract|path.sol:Contract>
--target-contract <Contract|path.sol:Contract>     repeatable
--target-selector <canonical ABI signature>        repeatable
```

### How target selection works

The importer uses `setUp()` as the boundary for what it considers a valid target. It recognizes:

- Direct top-level `targetContract(address(stateVariable))` calls
- Literal-sized `targetSelector` arrays populated exactly once

Anything dynamic — nested, conditional, delegated, incomplete, or unregistered — causes the import to **fail closed** (no output).

The `--target-contract` flags must exactly cover the statically registered contract types. Optional `--target-selector` values must exactly match the statically discovered actions. Each selected action and getter carries a source-level key like `test/CounterInvariant.t.sol:CounterInvariant.counter`, so two contracts with the same ABI signature on different instances stay distinct throughout the pipeline.

## Using your own Lean project

To import invariants into an external Lean project, your model module must define:

```lean
spec : Compiler.CompilationModel.CompilationModel
foundryInitial : Verity.ContractState
foundryModel : Verity.FoundrySpec.Model
foundryHandlers : Verity.FoundrySpec.Handlers
```

All in the same namespace (or the one you pass via `--namespace`).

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

**Notes on output paths:** `--out-dir` is required and relative — it resolves under the `--lean-project` root (or the current project root if omitted).

**Filesystem safety:** Source reads and output writes walk from an opened trusted-root descriptor using `openat`/`mkdirat` with `O_NOFOLLOW`. Output uses exclusive temporary creation, `fsync`, and descriptor-relative atomic `renameat`. Parent traversal and symlink races fail closed rather than escaping the trusted root. When `--lean-project` is explicit, its build roots are authoritative — the importer never falls back to the bridge process's current project.

## What Solidity is supported?

### Accepted (FoundrySpecIR V1)

| Category | Details |
|---|---|
| **Invariant functions** | `public` or `external`, zero-argument `invariant_*`, no modifiers |
| **Boundaries** | `assert(bool)`, `require(bool)` or `require(bool, "msg")`, `vm.assume(bool)`, return-expression observation, `unchecked { ... }` |
| **Scalar types** | `bool`; `uint8`–`uint256`; non-negative integer literals |
| **Reads (getters)** | Direct or through one statically named receiver; zero arguments; one scalar output; `view` or `pure` |
| **Actions** | Non-view functions where every input is `uint256`; zero-input actions allowed |
| **Casts** | Explicit casts among supported unsigned widths |
| **Arithmetic** | `+`, `-`, `*` (checked or wrapping); `/`, `%` — with Solidity overflow/underflow/div-by-zero semantics |
| **Comparison** | `==`, `!=`, `<`, `<=`, `>`, `>=` over compatible scalar types |
| **Boolean** | `!`, short-circuit `&&`, short-circuit `\|\|` |
| **Return values** | Evaluated for reversion/unsupported effects, but boolean value is ignored (same as Forge) |

### Rejected (fail-closed)

| Rejected pattern | Why |
|---|---|
| Modifier-bearing or inherited-only invariants | Modifier/inheritance effects aren't reconstructed |
| Dynamic getter receivers (`resolveTarget().count()`) | Runtime instance identity can't be linked to one Lean convention |
| Receiver absent from static `setUp()` registration | Runtime target instance can't be linked |
| Getter outside the harness and selected target contracts | Prevents unselected state from entering the model |
| Dynamic/nested/delegated/conditional `setUp()` registration | The exact action set isn't statically decidable |
| Action with any non-`uint256` input | `Handler.run` only accepts `List Uint256` |
| Getter arguments or multi-return getters | No V1 runtime representation |
| Signed integers, addresses, bytes, strings, arrays, tuples, mappings | Not in the V1 typed expression language |
| Branches, loops, assignments, mutation, calls, assembly, `try/catch` | Not in V1 statement semantics |
| User-defined `assert`/`require`/`assume` functions | Only Solidity built-ins and `vm.assume` are recognized |
| Ambiguous or out-of-range literals | Width can't be preserved soundly |
| `invariant.fail_on_revert = false` | V1 requires strict fail-on-revert semantics |
| Tool version drift, malformed AST/ABI, missing model links | Import is pinned and fail-closed |

Every rejection produces a structured diagnostic with `stage`, `code`, optional source span, reason, and remedy. Any diagnostic blocks output entirely.

## What gets generated?

For each imported invariant, `FoundryGenerated.lean` produces:

- The typed `FoundrySpecIR` value
- The logical state invariant
- An **initial-state obligation** (the invariant must hold before any handler runs)
- **Handler preservation obligations** (each handler must maintain the invariant)
- **Non-reversion obligations** (required by `fail_on_revert = true`)
- **Rollback obligations** over raw `ContractResult` reverts
- The **generic rollback theorem** for `Contract.run`-backed handlers

The generated module contains definitions and reusable theorems only. Proofs of model-specific properties (initial validity, preservation, non-reversion) live in separate user-owned modules that you write and control.

## Trust boundary

**What the importer checks:**

- Canonical ABI names, types, mutability, and arity
- Statically registered receiver identity
- The exact selected handler set
- Safe definitions of `spec`, `foundryInitial`, `foundryModel`, and `foundryHandlers` (rejects unsafe definitions with `FS_MODEL_UNSAFE`)

**What the importer does NOT do:**

- Execute `setUp()` or any consumer module initializers
- Prove EVM-to-model equivalence
- Modify user-owned proof modules

**You (the consumer) own:**

- The correspondence between deployed Solidity and your hand-written Lean model
- Initial state definitions
- Handler transition proofs
- The logical correspondence between your model and deployed Solidity

See [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) for the full architecture and exact trust boundary.

## Repository layout

| Path | What's there |
|---|---|
| `FoundryToLean/Compiler/` | Decoder, typed lowering, linkage, reporting, emitter, and Lean regressions |
| `FoundryToLean/Semantics.lean` | Executable V1 invariant and trace semantics |
| `FoundryToLean/SecureIO.lean`, `c/secure_io.c` | Descriptor-relative, race-resistant source reads and atomic output writes |
| `FoundryToLeanMain.lean` | Native CLI entry point |
| `FoundryToLean/Fixture*.lean` | Standalone consumer model, generated artifact, and completed proofs |
| `FoundryToLean/Compiler/fixtures/` | Positive and fail-closed Solidity/Foundry fixtures |
| `examples/balancer-reclamm/` | Pinned ReClamm fixture, model adapter, generated obligations, proofs, and mutation check |
| `scripts/` | E2E, trust, package-boundary, axiom, and Mermaid checks |
| `.github/workflows/ci.yml` | CI verification |

## Verification

```bash
make check
```

This runs the full suite: standalone Lake build, compile-time Lean regression tests, real `solc`/Forge CLI tests, deterministic import/check mutation tests, descriptor/symlink race tests, no-partial-emission tests, Forge fixtures, the Balancer ReClamm worked example, proof compilation, trust-source and axiom audits, package-boundary checks, whitespace checks, and lockfile-pinned Mermaid validation.
