#!/usr/bin/env bash
set -euo pipefail

EXAMPLE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$EXAMPLE/../.." && pwd)"
SOURCE="$EXAMPLE/foundry/ReClammInvariant.t.sol"
COMMITTED="$EXAMPLE/BalancerReClamm/Generated/FoundryGenerated.lean"
OUT_DIR="examples/balancer-reclamm/BalancerReClamm/Generated"
EXE="$ROOT/.lake/build/bin/verity-foundry"

COMMON=(
  --root "$EXAMPLE"
  --source foundry/ReClammInvariant.t.sol
  --invariant-contract ReClammInvariant
  --target-contract ReClammExactInHandler
  --model BalancerReClamm.Adapter
  --lean-project "$ROOT"
)

cd "$ROOT"
lake build verity-foundry BalancerReClamm.Adapter
forge test --root "$EXAMPLE" --use "$(command -v solc)"

scratch="$(mktemp -d "$ROOT/.balancer-reclamm-check.XXXXXX")"
source_backup="$scratch/ReClammInvariant.t.sol"
cp "$SOURCE" "$source_backup"
restore() {
  cp "$source_backup" "$SOURCE"
  rm -rf "$scratch"
}
trap restore EXIT INT TERM

scratch_out="${scratch#"$ROOT/"}/generated"
"$EXE" import "${COMMON[@]}" --out-dir "$scratch_out"
if ! cmp -s "$scratch/generated/FoundryGenerated.lean" "$COMMITTED"; then
  diff -u "$COMMITTED" "$scratch/generated/FoundryGenerated.lean" || true
  echo "generated ReClamm artifact differs from the committed file" >&2
  exit 1
fi

"$EXE" check "${COMMON[@]}" --out-dir "$OUT_DIR"
lake build BalancerReClamm.Proofs
python3 scripts/check_trust.py

python3 - "$SOURCE" <<'PY'
from pathlib import Path
import sys

path = Path(sys.argv[1])
source = path.read_text(encoding="utf-8")
old = "assert(handler.afterProduct() >= handler.beforeProduct());"
new = "assert(handler.afterProduct() > handler.beforeProduct());"
if source.count(old) != 1:
    raise SystemExit(f"expected exactly one invariant comparison to mutate, found {source.count(old)}")
path.write_text(source.replace(old, new), encoding="utf-8")
PY

mutation_log="$scratch/mutation.log"
if "$EXE" check "${COMMON[@]}" --out-dir "$OUT_DIR" >"$mutation_log" 2>&1; then
  echo "mutating >= to > unexpectedly passed importer check" >&2
  exit 1
fi
python3 - "$mutation_log" <<'PY'
from pathlib import Path
import sys

output = Path(sys.argv[1]).read_text(encoding="utf-8")
if "FS_CHECK_MISMATCH" not in output:
    raise SystemExit(f"mutation failed for the wrong reason:\n{output}")
PY

cp "$source_backup" "$SOURCE"
cmp -s "$source_backup" "$SOURCE"
echo "Balancer ReClamm importer example checks passed."
