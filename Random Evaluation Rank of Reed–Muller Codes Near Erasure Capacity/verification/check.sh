#!/usr/bin/env bash
# Run from any directory. The optional --finite mode needs only Python and a SHA-256 tool.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_ABORT_ON_PANIC=1 PYTHONDONTWRITEBYTECODE=1
if command -v sha256sum >/dev/null; then
  sha256sum -c verification/library.sha256 > /dev/null
  sha256sum -c verification/papers.sha256 > /dev/null
else
  shasum -a 256 -c verification/library.sha256 > /dev/null
  shasum -a 256 -c verification/papers.sha256 > /dev/null
fi
echo "Library and manuscript checksums match."
checks=verification/checks
python3 "$checks/constants.py" --check "$checks/constants.json"
for audit in rank_audit mask_check mixed_check; do
  python3 -O "$checks/$audit.py" | cmp - "$checks/$audit.json"
  echo "$audit matched."
done
if [[ "${1:-}" == --finite ]]; then exit 0; fi
if [[ $# != 0 ]]; then echo "Usage: bash verification/check.sh [--finite]" >&2; exit 2; fi
lake build RM
lake env lean -DwarningAsError=true "$checks/Expanded.lean"
lake env lean -DwarningAsError=true "$checks/Limits.lean"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
lake env lean verification/Inventory.lean > "$tmp/roots"
python3 - "$tmp" <<'PY'
from pathlib import Path
import sys
tmp=Path(sys.argv[1])
got=sorted(line[4:] for line in (tmp/'roots').read_text().splitlines() if line.startswith("THM RM."))
want=Path('verification/public-roots.txt').read_text().splitlines()
if got!=want or len(got)!=1286:
    raise SystemExit('Public theorem inventory mismatch')
print(f'Checked {len(got)} public theorem roots.')
PY
lake env python3 "$checks/goal_mutations.py" > "$tmp/targets.json"
python3 - "$tmp/targets.json" <<'PY'
import json,sys
report=json.load(open(sys.argv[1]))
if not report['baseline_accepted'] or report['mutated_targets_rejected']!=6:
    raise SystemExit('Unexpected target check result')
print('Accepted the original statement and rejected all six changed targets.')
PY
