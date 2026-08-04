#!/usr/bin/env python3
"""Compile the axiom audit and enforce the approved Lean foundation."""

from __future__ import annotations

import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
APPROVED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {
    "Verity.FoundrySpec.finiteTrace_invariant",
    "Verity.FoundrySpec.finiteTrace_sound",
    "Verity.FoundrySpec.ContractTraceModel.ofContract_reversionPreservation",
    "FoundryToLean.FixtureGenerated.Proofs.invariant_count_initial",
    "FoundryToLean.FixtureGenerated.Proofs.invariant_count_preservation",
    "FoundryToLean.FixtureGenerated.Proofs.invariant_count_nonreversion",
    "BalancerReClamm.Proofs.invariant_product_initial",
    "BalancerReClamm.Proofs.invariant_product_preservation",
    "BalancerReClamm.Proofs.invariant_product_nonreversion",
}


def main() -> None:
    result = subprocess.run(
        ["lake", "env", "lean", "AxiomAudit.lean"],
        cwd=ROOT,
        text=True,
        capture_output=True,
        check=False,
    )
    output = result.stdout + result.stderr
    if result.returncode:
        raise SystemExit(output)

    entries = re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]", output, re.DOTALL)
    names = {name for name, _ in entries}
    if names != EXPECTED:
        raise SystemExit(f"axiom audit covered {sorted(names)}, expected {sorted(EXPECTED)}")

    unexpected: dict[str, list[str]] = {}
    for name, body in entries:
        axioms = [part.strip() for part in body.replace("\n", " ").split(",") if part.strip()]
        extras = sorted(set(axioms) - APPROVED)
        if extras:
            unexpected[name] = extras
    if unexpected:
        raise SystemExit(f"unexpected axioms: {unexpected}")

    print("axiom audit passed: only propext, Classical.choice, and Quot.sound")


if __name__ == "__main__":
    main()
