#!/usr/bin/env bash
set -euo pipefail

ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT

python3 - "$ROOT" "$TMP" <<'PY'
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
out = Path(sys.argv[2])
blocks = []
for path in (root / "README.md", root / "docs" / "ARCHITECTURE.md"):
    source = path.read_text(encoding="utf-8")
    blocks.extend(re.findall(r"```mermaid\n(.*?)```", source, flags=re.DOTALL))
if not blocks:
    raise SystemExit("no Mermaid blocks found")
for index, block in enumerate(blocks):
    (out / f"diagram-{index}.mmd").write_text(block, encoding="utf-8")
PY

cd "$TMP"
cp "$ROOT/scripts/mermaid/package.json" "$ROOT/scripts/mermaid/package-lock.json" .
npm ci --silent --ignore-scripts
node --input-type=module <<'JS'
import fs from 'node:fs/promises';
import mermaid from 'mermaid';

const files = (await fs.readdir('.')).filter((name) => name.endsWith('.mmd')).sort();
for (const file of files) {
  await mermaid.parse(await fs.readFile(file, 'utf8'));
}
JS

echo "Mermaid syntax validation passed."
