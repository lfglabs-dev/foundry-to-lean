#!/usr/bin/env python3
"""Enforce standalone package boundaries and the public dependency pin."""

from __future__ import annotations

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PIN = "4895d4fc0d5d1a3bb4583e30c7d9170c3da3d736"
PRODUCTION = [
    ROOT / "FoundryToLean" / "Semantics.lean",
    ROOT / "FoundryToLean" / "SecureIO.lean",
    ROOT / "FoundryToLean" / "ModuleInput.lean",
    ROOT / "FoundryToLean" / "Compiler.lean",
    *sorted(
        path
        for path in (ROOT / "FoundryToLean" / "Compiler").glob("*.lean")
        if not path.stem.endswith("Test")
    ),
    ROOT / "FoundryToLeanMain.lean",
]
def main() -> None:
    lakefile = (ROOT / "lakefile.lean").read_text(encoding="utf-8")
    assert PIN in lakefile, "public Verity dependency is not pinned to the reviewed commit"
    assert "https://github.com/lfglabs-dev/verity.git" in lakefile
    production_target = lakefile.split("lean_lib FoundryToLean where", 1)[1].split(
        "@[default_target]", 1
    )[0]
    assert "Test" not in production_target, "production library includes test modules"
    assert "Fixture" not in production_target, "production library includes fixture modules"

    workflow = (ROOT / ".github" / "workflows" / "ci.yml").read_text(encoding="utf-8")
    mutable_actions = [
        reference
        for reference in re.findall(r"(?m)^\s*-?\s*uses:\s*([^\s#]+)", workflow)
        if not re.search(r"@[0-9a-f]{40}$", reference)
    ]
    assert not mutable_actions, f"CI actions must use immutable commit SHAs: {mutable_actions}"
    assert "foundry_v1.5.0_linux_amd64.tar.gz" in workflow
    assert "5cd98f9092bcc28be087939491f786b2bf3ed55e492996a409e29519b8ab4dc8" in workflow
    assert "1274e5c4621ae478090c5a1f48466fd3c5f658ed9e14b15a0b213dc806215468" in workflow
    mermaid_check = (ROOT / "scripts" / "check_mermaid.sh").read_text(encoding="utf-8")
    assert "npm ci" in mermaid_check, "Mermaid validation must install from the lockfile"
    assert (ROOT / "scripts" / "mermaid" / "package-lock.json").is_file()

    failures: list[str] = []
    for path in PRODUCTION:
        text = path.read_text(encoding="utf-8")
        for line_number, line in enumerate(text.splitlines(), start=1):
            match = re.match(r"\s*import\s+(.+)", line)
            if not match:
                continue
            module = match.group(1).strip()
            if module.startswith("FoundryToLean.Fixture") or module.endswith((".Test", ".SemanticsTest")):
                failures.append(f"{path.relative_to(ROOT)}:{line_number}: production imports {module}")
    if failures:
        raise SystemExit("\n".join(failures))
    print("package-boundary check passed")


if __name__ == "__main__":
    main()
