#!/usr/bin/env python3
"""End-to-end tests for the native Lean CLI. Python only orchestrates processes."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "FoundryToLean" / "Compiler" / "fixtures"
EXE = ROOT / ".lake" / "build" / "bin" / "verity-foundry"
GOLDEN = ROOT / "FoundryToLean" / "FixtureGenerated" / "FoundryGenerated.lean"


def run(
    *args: str,
    expected: int = 0,
    env: dict[str, str] | None = None,
    cwd: Path = ROOT,
) -> subprocess.CompletedProcess[str]:
    result = subprocess.run(
        [str(EXE), *args],
        cwd=cwd,
        text=True,
        capture_output=True,
        check=False,
        env=env,
    )
    if result.returncode != expected:
        raise AssertionError(
            f"expected exit {expected}, got {result.returncode}: {' '.join(args)}\n"
            f"stdout:\n{result.stdout}\nstderr:\n{result.stderr}"
        )
    return result


def parsed(result: subprocess.CompletedProcess[str]) -> dict:
    try:
        return json.loads(result.stdout)
    except json.JSONDecodeError as error:
        raise AssertionError(f"CLI did not emit JSON: {result.stdout!r}") from error


def codes(report: dict) -> list[str]:
    return [item["code"] for item in report["diagnostics"]]


def parsed_stderr(result: subprocess.CompletedProcess[str]) -> list[dict]:
    try:
        value = json.loads(result.stderr)
    except json.JSONDecodeError as error:
        raise AssertionError(
            f"CLI did not emit structured diagnostics on stderr: {result.stderr!r}"
        ) from error
    assert isinstance(value, list)
    return value


def inspect(source: str, invariant: str, *targets: str, expected: int = 0) -> dict:
    args = [
        "inspect",
        "--root",
        str(FIXTURES),
        "--source",
        source,
        "--invariant-contract",
        invariant,
    ]
    for target in targets:
        args += ["--target-contract", target]
    return parsed(run(*args, expected=expected))


def main() -> None:
    if not EXE.is_file():
        raise AssertionError(f"native executable is missing: {EXE}")

    positive_inspect = inspect("InvariantHarness.sol", "Harness", "Target")
    assert positive_inspect["diagnostics"] == []
    assert positive_inspect["invariants"][0]["lowered"] is True
    assert positive_inspect["invariants"][0]["getters"] == [
        "InvariantHarness.sol:Harness.target::count()"
    ]
    assert positive_inspect["invariants"][0]["actions"] == [
        "InvariantHarness.sol:Harness.target::resetZero(uint256)",
        "InvariantHarness.sol:Harness.target::setZero(uint256)",
    ]

    selector_inspect = inspect(
        "StaticTargetSelectorHarness.sol",
        "StaticTargetSelectorHarness",
        "SelectorTarget",
    )
    assert selector_inspect["diagnostics"] == []
    assert selector_inspect["invariants"][0]["actions"] == [
        "StaticTargetSelectorHarness.sol:StaticTargetSelectorHarness.target::setZero(uint256)"
    ]

    conditional_target = inspect(
        "ConditionalTargetHarness.sol",
        "ConditionalTargetHarness",
        "ConditionalTarget",
        expected=1,
    )
    assert codes(conditional_target) == [
        "FS_DISCOVER_GETTER_RECEIVER_UNREGISTERED",
        "FS_DISCOVER_SETUP_DYNAMIC",
        "FS_LOWER_GETTER_NOT_DISCOVERED",
    ]

    incomplete_selector = inspect(
        "IncompleteTargetSelectorHarness.sol",
        "IncompleteTargetSelectorHarness",
        "IncompleteSelectorTarget",
        expected=1,
    )
    assert codes(incomplete_selector) == [
        "FS_DISCOVER_GETTER_RECEIVER_UNREGISTERED",
        "FS_DISCOVER_SETUP_DYNAMIC",
        "FS_LOWER_GETTER_NOT_DISCOVERED",
    ]

    reassigned_target = inspect(
        "ReassignedTargetHarness.sol",
        "ReassignedTargetHarness",
        "ReassignedTarget",
        expected=1,
    )
    assert codes(reassigned_target) == [
        "FS_DISCOVER_GETTER_RECEIVER_UNREGISTERED",
        "FS_DISCOVER_SETUP_DYNAMIC",
        "FS_LOWER_GETTER_NOT_DISCOVERED",
    ]

    boundary = inspect("BoundaryHarness.sol", "BoundaryHarness", "BoundaryTarget")
    assert boundary["diagnostics"] == []
    assert boundary["invariants"][0]["lowered"] is True

    modifier = inspect(
        "ModifierHarness.sol", "ModifierHarness", "ModifierTarget", expected=1
    )
    assert codes(modifier) == ["FS_DISCOVER_INVARIANT_MODIFIER"]

    dynamic = inspect(
        "DynamicReceiverHarness.sol", "DynamicHarness", "DynamicTarget", expected=1
    )
    assert codes(dynamic) == [
        "FS_DISCOVER_GETTER_RECEIVER_UNSUPPORTED",
        "FS_LOWER_GETTER_NOT_DISCOVERED",
    ]

    dynamic_require = inspect(
        "DynamicRequireHarness.sol", "RequireHarness", "RequireTarget", expected=1
    )
    assert codes(dynamic_require) == ["FS_LOWER_UNSUPPORTED_CONSTRUCT"]

    fake_assume = inspect(
        "FakeVmAssumeHarness.sol", "FakeAssumeHarness", "FakeAssumeTarget", expected=1
    )
    assert codes(fake_assume) == ["FS_LOWER_UNSUPPORTED_CONSTRUCT"]

    duplicate = inspect(
        "DuplicateActionHarness.sol",
        "DuplicateActionHarness",
        "FirstTarget",
        "SecondTarget",
    )
    assert duplicate["diagnostics"] == []
    assert duplicate["invariants"][0]["actions"] == [
        "DuplicateActionHarness.sol:DuplicateActionHarness.first::setZero(uint256)",
        "DuplicateActionHarness.sol:DuplicateActionHarness.second::setZero(uint256)",
    ]

    duplicate_getter = inspect(
        "DuplicateGetterHarness.sol",
        "DuplicateGetterHarness",
        "FirstReadTarget",
        "SecondReadTarget",
    )
    assert duplicate_getter["diagnostics"] == []
    assert duplicate_getter["invariants"][0]["getters"] == [
        "DuplicateGetterHarness.sol:DuplicateGetterHarness.first::count()",
        "DuplicateGetterHarness.sol:DuplicateGetterHarness.second::count()",
    ]

    unselected_getter = inspect(
        "UnselectedGetterHarness.sol",
        "UnselectedGetterHarness",
        "SelectedTarget",
        expected=1,
    )
    assert codes(unselected_getter) == [
        "FS_DISCOVER_GETTER_RECEIVER_UNREGISTERED",
        "FS_LOWER_GETTER_NOT_DISCOVERED",
    ]

    common = [
        "--root",
        str(FIXTURES),
        "--source",
        "InvariantHarness.sol",
        "--invariant-contract",
        "Harness",
        "--target-contract",
        "Target",
        "--model",
        "FoundryToLean.Fixture",
        "--lean-project",
        str(ROOT),
    ]

    with tempfile.TemporaryDirectory(prefix="foundry-initializer-") as temp:
        sentinel = Path(temp) / "initializer-ran"
        environment = os.environ.copy()
        environment["FOUNDRY_TO_LEAN_TEST_INIT_SENTINEL"] = str(sentinel)
        report = run("report", *common, env=environment)
        assert not sentinel.exists(), "dynamic model loading executed a consumer initializer"
    assert "FoundrySpec import plan v1" in report.stdout
    assert "[matched] getter InvariantHarness.sol:Harness.target::count()" in report.stdout
    assert "Diagnostics:\n  <none>" in report.stdout

    invalid_module = parsed_stderr(
        run("report", *common, "--model", "invalid-module", expected=1)
    )
    assert [item["code"] for item in invalid_module] == ["FS_MODEL_MODULE_NAME"]

    with tempfile.TemporaryDirectory(prefix="foundry-empty-consumer-") as temp:
        empty_project = Path(temp)
        (empty_project / ".lake" / "build" / "lib" / "lean").mkdir(parents=True)
        poisoned_search_path = os.environ.copy()
        poisoned_roots = [ROOT / ".lake" / "build" / "lib" / "lean"]
        poisoned_roots.extend(
            package / ".lake" / "build" / "lib" / "lean"
            for package in (ROOT / ".lake" / "packages").iterdir()
        )
        poisoned_search_path["LEAN_PATH"] = os.pathsep.join(map(str, poisoned_roots))
        shadowed = run(
            "report",
            *common,
            "--lean-project",
            str(empty_project),
            env=poisoned_search_path,
            expected=1,
        )
        shadowed_diagnostics = parsed_stderr(shadowed)
        assert [item["code"] for item in shadowed_diagnostics] == ["FS_MODEL_LOAD"]
        assert shadowed_diagnostics[0]["stage"] == "link"

    missing_project = run(
        "report",
        *common,
        "--lean-project",
        str(ROOT / ".missing-lean-project"),
        expected=1,
    )
    assert [item["code"] for item in parsed_stderr(missing_project)] == [
        "FS_MODEL_SEARCH_PATH"
    ]

    with tempfile.TemporaryDirectory(prefix="foundry-unreadable-packages-") as temp:
        isolated_cwd = Path(temp)
        packages = isolated_cwd / ".lake" / "packages"
        packages.mkdir(parents=True)
        packages.chmod(0)
        try:
            unreadable_search = run(
                "report",
                *common[:-2],
                expected=1,
                cwd=isolated_cwd,
            )
        finally:
            packages.chmod(0o700)
        assert [item["code"] for item in parsed_stderr(unreadable_search)] == [
            "FS_MODEL_SEARCH_IO"
        ]

    generated_dir = Path(tempfile.mkdtemp(prefix=".cli-generated-", dir=ROOT))
    relative_generated_dir = generated_dir.relative_to(ROOT)
    try:
        imported = parsed(run("import", *common, "--out-dir", str(relative_generated_dir)))
        assert imported["diagnostics"] == []
        artifact = generated_dir / "FoundryGenerated.lean"
        assert artifact.read_bytes() == GOLDEN.read_bytes()

        checked = parsed(run("check", *common, "--out-dir", str(relative_generated_dir)))
        assert checked == imported

        artifact.write_text(artifact.read_text(encoding="utf-8") + "\n-- mutation\n", encoding="utf-8")
        stale = run("check", *common, "--out-dir", str(relative_generated_dir), expected=1)
        assert "FS_CHECK_MISMATCH" in stale.stderr
        assert artifact.read_text(encoding="utf-8").endswith("-- mutation\n")

        parsed(run("import", *common, "--out-dir", str(relative_generated_dir)))
        assert artifact.read_bytes() == GOLDEN.read_bytes()
    finally:
        shutil.rmtree(generated_dir, ignore_errors=True)

    no_partial_dir = Path(tempfile.mkdtemp(prefix=".cli-no-partial-", dir=ROOT))
    try:
        sentinel = no_partial_dir / "FoundryGenerated.lean"
        sentinel.write_text("sentinel\n", encoding="utf-8")
        failed = run(
            "import",
            *common,
            "--target-selector",
            "missing()",
            "--out-dir",
            str(no_partial_dir.relative_to(ROOT)),
            expected=1,
        )
        assert "FS_DISCOVER_SETUP_SELECTOR_MISMATCH" in failed.stderr
        assert sentinel.read_text(encoding="utf-8") == "sentinel\n"
    finally:
        shutil.rmtree(no_partial_dir, ignore_errors=True)

    with tempfile.TemporaryDirectory(prefix="foundry-absolute-output-") as temp:
        rejected_absolute_output = run(
            "import", *common, "--out-dir", temp, expected=1
        )
        assert "FS_OUTPUT_PATH_INVALID" in rejected_absolute_output.stderr

    with tempfile.TemporaryDirectory(prefix="foundry-output-target-") as external:
        link = ROOT / ".cli-output-symlink"
        link.symlink_to(external, target_is_directory=True)
        try:
            rejected_output_symlink = run(
                "import", *common, "--out-dir", link.name, expected=1
            )
            assert "FS_OUTPUT_PATH_INVALID" in rejected_output_symlink.stderr
        finally:
            link.unlink(missing_ok=True)

    write_failure_dir = Path(tempfile.mkdtemp(prefix=".cli-write-failure-", dir=ROOT))
    try:
        write_failure_dir.chmod(0o500)
        write_failure = run(
            "import",
            *common,
            "--out-dir",
            str(write_failure_dir.relative_to(ROOT)),
            expected=1,
        )
        assert "FS_OUTPUT_WRITE" in write_failure.stderr
    finally:
        write_failure_dir.chmod(0o700)
        shutil.rmtree(write_failure_dir, ignore_errors=True)

    read_failure_dir = Path(tempfile.mkdtemp(prefix=".cli-read-failure-", dir=ROOT))
    artifact = read_failure_dir / "FoundryGenerated.lean"
    try:
        artifact.write_text("unreadable\n", encoding="utf-8")
        artifact.chmod(0)
        read_failure = run(
            "check",
            *common,
            "--out-dir",
            str(read_failure_dir.relative_to(ROOT)),
            expected=1,
        )
        assert "FS_OUTPUT_READ" in read_failure.stderr
    finally:
        artifact.chmod(0o600)
        shutil.rmtree(read_failure_dir, ignore_errors=True)

    with tempfile.TemporaryDirectory(prefix="foundry-config-") as temp:
        root = Path(temp)
        shutil.copy(FIXTURES / "InvariantHarness.sol", root / "InvariantHarness.sol")
        (root / "foundry.toml").write_text(
            '[profile.default]\nsrc = "."\nout = "out"\n\n[invariant]\nfail_on_revert = false\n',
            encoding="utf-8",
        )
        bad_config = parsed(
            run(
                "inspect",
                "--root",
                str(root),
                "--source",
                "InvariantHarness.sol",
                "--invariant-contract",
                "Harness",
                "--target-contract",
                "Target",
                expected=1,
            )
        )
        assert codes(bad_config) == ["FS_CONFIG_FAIL_ON_REVERT"]

    traversal = run(
        "inspect",
        "--root",
        str(FIXTURES),
        "--source",
        "../Compiler.lean",
        "--invariant-contract",
        "Harness",
        "--target-contract",
        "Target",
        expected=1,
    )
    assert "FS_SOURCE_PATH_INVALID" in traversal.stderr

    absolute = run(
        "inspect",
        "--root",
        str(FIXTURES),
        "--source",
        str(FIXTURES / "InvariantHarness.sol"),
        "--invariant-contract",
        "Harness",
        "--target-contract",
        "Target",
        expected=1,
    )
    assert "FS_SOURCE_PATH_INVALID" in absolute.stderr

    with tempfile.TemporaryDirectory(prefix="foundry-symlink-") as temp:
        root = Path(temp)
        shutil.copy(FIXTURES / "foundry.toml", root / "foundry.toml")
        (root / "InvariantHarness.sol").symlink_to(FIXTURES / "InvariantHarness.sol")
        escaped_symlink = run(
            "inspect",
            "--root",
            str(root),
            "--source",
            "InvariantHarness.sol",
            "--invariant-contract",
            "Harness",
            "--target-contract",
            "Target",
            expected=1,
        )
        assert "FS_SOURCE_PATH_INVALID" in escaped_symlink.stderr

    print("native CLI end-to-end tests passed")


if __name__ == "__main__":
    main()
