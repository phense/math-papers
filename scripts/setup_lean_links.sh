#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"

RAW_FORMAL_PAPERS="${1:-${FORMAL_PAPERS_DIR:-$REPO_ROOT/../mathSuperAgent/corpus/formal-papers}}"
FORMAL_PAPERS="$(cd "$RAW_FORMAL_PAPERS" 2>/dev/null && pwd || true)"
SHARED_PACKAGES="$FORMAL_PAPERS/.lake/packages"

if [[ -z "$FORMAL_PAPERS" || ! -d "$FORMAL_PAPERS" ]]; then
  echo "error: shared formal-papers checkout not found at $RAW_FORMAL_PAPERS" >&2
  exit 1
fi

if [[ ! -d "$SHARED_PACKAGES" ]]; then
  echo "error: shared Lean packages directory not found at $SHARED_PACKAGES" >&2
  exit 1
fi

actual_rev="$(git -C "$FORMAL_PAPERS" rev-parse HEAD)"

count=0
for lean_dir in "$REPO_ROOT"/[0-9][0-9]-*/lean; do
  [[ -d "$lean_dir" ]] || continue
  manifest="$lean_dir/lake-manifest.json"
  if [[ ! -f "$manifest" ]]; then
    echo "error: missing manifest $manifest" >&2
    exit 1
  fi

  pinned_rev="$(python3 - "$manifest" <<'PY'
import json
import sys
from pathlib import Path

data = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
for pkg in data.get("packages", []):
    if pkg.get("name") == "FormalPapers":
        print(pkg.get("rev", ""))
        break
PY
)"

  if [[ -z "$pinned_rev" ]]; then
    echo "error: FormalPapers entry missing in $manifest" >&2
    exit 1
  fi

  if [[ "$actual_rev" != "$pinned_rev" ]]; then
    echo "error: shared formal-papers HEAD ($actual_rev) does not match pinned rev ($pinned_rev) in $manifest" >&2
    exit 1
  fi

  mkdir -p "$lean_dir/.lake"
  pkg_dir="$lean_dir/.lake/packages"
  if [[ -L "$pkg_dir" ]]; then
    rm "$pkg_dir"
  elif [[ -e "$pkg_dir" && ! -d "$pkg_dir" ]]; then
    echo "error: $pkg_dir exists and is not a directory; refusing to overwrite" >&2
    exit 1
  fi
  mkdir -p "$pkg_dir"

  if [[ -e "$pkg_dir/FormalPapers" && ! -L "$pkg_dir/FormalPapers" ]]; then
    echo "error: $pkg_dir/FormalPapers exists and is not a symlink; refusing to overwrite" >&2
    exit 1
  fi
  ln -sfn "$FORMAL_PAPERS" "$pkg_dir/FormalPapers"

  dep_count=0
  for dep_dir in "$SHARED_PACKAGES"/*; do
    [[ -d "$dep_dir" ]] || continue
    dep_name="$(basename "$dep_dir")"
    if [[ -e "$pkg_dir/$dep_name" && ! -L "$pkg_dir/$dep_name" ]]; then
      echo "error: $pkg_dir/$dep_name exists and is not a symlink; refusing to overwrite" >&2
      exit 1
    fi
    ln -sfn "$dep_dir" "$pkg_dir/$dep_name"
    dep_count=$((dep_count + 1))
  done

  count=$((count + 1))
  echo "linked $(basename "$(dirname "$lean_dir")")/lean/.lake/packages/{FormalPapers + $dep_count deps} -> $FORMAL_PAPERS"
done

if [[ "$count" -eq 0 ]]; then
  echo "error: no [0-9][0-9]-*/lean directories found under $REPO_ROOT" >&2
  exit 1
fi

echo "Verified $count Lean package link set(s)."
