#!/usr/bin/env bash
# Run after lake build. Each process replays one module against its imports.
set -euo pipefail

cd "$(dirname "$0")/.."
LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH
export LEAN_NUM_THREADS=1
for source in LindelofHypothesis.lean LindelofHypothesis/*.lean; do
  module="$(printf '%s' "$source" | sed -e 's/\.lean$//' -e 's@/@.@g')"
  CHECK_MODULE="$module" lean -DwarningAsError=true checks/ReplayOne.lean
done
find vendor/openai-math/OAI -type f -name '*.lean' -print | LC_ALL=C sort |
while IFS= read -r source; do
  module="${source#vendor/openai-math/}"
  module="${module%.lean}"
  CHECK_MODULE="${module//\//.}" lean -DwarningAsError=true checks/ReplayOne.lean
done
