# Balancer ReClamm exact-in rounding example

This is a small, executable Foundry-to-Lean example based on the upstream Verity benchmark case `Benchmark/Cases/Balancer/ReClammSwapRounding` at commit `9ec4adc4424b039797c44c61760c0668b6a79afc`.

Pinned upstream sources:

- [exact-in quote model](https://github.com/lfglabs-dev/verity-benchmark/blob/9ec4adc4424b039797c44c61760c0668b6a79afc/Benchmark/Cases/Balancer/ReClammSwapRounding/Contract.lean#L123-L142)
- [fixed-virtual-balance product specification](https://github.com/lfglabs-dev/verity-benchmark/blob/9ec4adc4424b039797c44c61760c0668b6a79afc/Benchmark/Cases/Balancer/ReClammSwapRounding/Specs.lean#L17-L30)
- [round-down product lemma](https://github.com/lfglabs-dev/verity-benchmark/blob/9ec4adc4424b039797c44c61760c0668b6a79afc/Benchmark/Cases/Balancer/ReClammSwapRounding/Proofs.lean#L70-L83)

## Scope

The example fixes real and virtual balances at 1,000 per side, selects only the exact-in A to B direction, and bounds the fuzzed input with `% 1001`. The output quote uses integer division, so it rounds down. The imported Solidity invariant checks that the product of total balances after the quote is at least the product before it.

This demonstrates the benchmark's rounding argument through the importer. It is not a claim of equivalence to Balancer's production ReClamm implementation, not coverage of both swap directions or exact-out swaps, and not a verification of Balancer PR #1665 or the Vault integration.

## Files

- `foundry/ReClammInvariant.t.sol`: static Foundry target, one uint256 action, and `invariant_productDoesNotDecrease`.
- `BalancerReClamm/Model.lean`: bounded exact-in quote and the adapted product lemma.
- `BalancerReClamm/Adapter.lean`: thin `spec`, `foundryInitial`, `foundryModel`, and `foundryHandlers` conventions.
- `BalancerReClamm/Generated/FoundryGenerated.lean`: deterministic importer output; do not hand-edit.
- `BalancerReClamm/Proofs.lean`: user-owned initial, preservation, and non-reversion proofs.
- `check.sh`: generation, committed-artifact, proof, trust, Foundry, and mutation checks.

## Reproduce

From the repository root:

```sh
make example-balancer-reclamm
```

The check regenerates into a temporary directory and compares it byte-for-byte with the committed artifact. It also confirms that changing the Solidity comparison from `>=` to `>` makes `verity-foundry check` reject the committed artifact, then restores the source before exiting.
