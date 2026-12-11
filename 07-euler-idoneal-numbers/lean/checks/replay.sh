#!/usr/bin/env bash
# Run after lake build. Each process replays one module against its imports.
set -euo pipefail

cd "$(dirname "$0")/.."
LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH
export LEAN_NUM_THREADS=1
for source in EulerIdonealNumbers.lean EulerIdonealNumbers/*.lean Weinberger/GRH.lean Erdos985/Analytic/Principal.lean; do
  module="$(printf '%s' "$source" | sed -e 's/\.lean$//' -e 's@/@.@g')"
  CHECK_MODULE="$module" lean -DwarningAsError=true checks/ReplayOne.lean
done
