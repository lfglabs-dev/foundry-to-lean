#!/usr/bin/env python3
"""Reject project-owned proof placeholders and axioms in Lean source."""

from __future__ import annotations

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SKIP_PARTS = {".lake", ".git"}


def code_without_comments_or_strings(text: str) -> str:
    out: list[str] = []
    index = 0
    block_depth = 0
    in_string = False
    while index < len(text):
        pair = text[index : index + 2]
        char = text[index]
        if block_depth:
            if pair == "/-":
                block_depth += 1
                index += 2
            elif pair == "-/":
                block_depth -= 1
                index += 2
            else:
                out.append("\n" if char == "\n" else " ")
                index += 1
        elif in_string:
            if char == "\\":
                out.extend("  ")
                index += 2
            elif char == '"':
                in_string = False
                out.append(" ")
                index += 1
            else:
                out.append("\n" if char == "\n" else " ")
                index += 1
        elif pair == "/-":
            block_depth = 1
            out.extend("  ")
            index += 2
        elif pair == "--":
            newline = text.find("\n", index)
            if newline == -1:
                out.extend(" " * (len(text) - index))
                break
            out.extend(" " * (newline - index))
            index = newline
        elif char == '"':
            in_string = True
            out.append(" ")
            index += 1
        else:
            out.append(char)
            index += 1
    return "".join(out)


def main() -> None:
    failures: list[str] = []
    for path in sorted(ROOT.rglob("*.lean")):
        if any(part in SKIP_PARTS for part in path.parts):
            continue
        code = code_without_comments_or_strings(path.read_text(encoding="utf-8"))
        for token in ("sorry", "admit"):
            for match in re.finditer(rf"\b{token}\b", code):
                line = code.count("\n", 0, match.start()) + 1
                failures.append(f"{path.relative_to(ROOT)}:{line}: forbidden {token}")
        for match in re.finditer(r"(?m)^\s*axiom\s+", code):
            line = code.count("\n", 0, match.start()) + 1
            failures.append(f"{path.relative_to(ROOT)}:{line}: project-defined axiom")
    if failures:
        raise SystemExit("\n".join(failures))
    print("trust-source check passed: no sorry, admit, or project-defined axioms")


if __name__ == "__main__":
    main()
