#!/usr/bin/env bash
# Stream the selected proofs and their dependencies into an independent checker.
set -euo pipefail
cd "$(dirname "$0")/.."
bin="$(lean --print-prefix)/bin"
if [[ -z "${LEAN_PATH:-}" ]]; then
  LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export LEAN_PATH
fi
targets=()
while IFS= read -r name; do
  targets+=("$name")
done < <(python3 -c 'import json
for name in json.load(open("checks/Nanoda.json"))["pp_declars"]:
    if name.startswith("MathPapers."):
        print(name)')
(( ${#targets[@]} >= 21 ))
"$bin/leanexport" VonKochPrimeError -- "${targets[@]}" |
  "$bin/nanoda_bin" checks/Nanoda.json
