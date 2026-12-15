#!/usr/bin/env bash
# Run from any directory. Nothing outside the package or its pinned inputs is imported.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1 RUST_MIN_STACK=67108864
ulimit -Ss 65520
base=.lake/packages/VonKochPrimeError/02-von-koch-prime-error/lean/checks
mkdir -p .lake

lean --version
lake build 2>&1 | tee .lake/build02b.log
lake env lean --run "$base/ExportRoots.lean" SignedAbelRemainder >.lake/roots02b.txt
python3 -B checks/inventory.py

check_lean() {
  local name="$1" source="$2" log=".lake/test$1.txt"
  if ! lake env lean -DwarningAsError=true "$source" >"$log" 2>&1; then
    cat "$log" >&2
    return 1
  fi
  printf '%s passed\n' "$name"
}
for item in StandardImports Contracts Audit Paper02; do
  check_lean "$item" "checks/$item.lean"
done
check_lean Conditional .lake/Conditional.lean
lake env lean --run checks/Replay.lean | tee .lake/replay.log
lake env python3 -B checks/nanoda.py | tee .lake/nanoda.log
python3 -B checks/reconcile.py
