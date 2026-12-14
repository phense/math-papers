#!/usr/bin/env bash
# Run after the build. Stream the full proof into the second type checker.
set -euo pipefail
cd "$(dirname "$0")/.."
bin="$(lean --print-prefix)/bin"
if [[ -z "${LEAN_PATH:-}" ]]; then
  LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export LEAN_PATH
fi
exec "$bin/leanexport" LindelofHypothesis.LindelofProof -- MathPapers.LindelofHypothesis.lindelof |
  "$bin/nanoda_bin" checks/Nanoda.json
