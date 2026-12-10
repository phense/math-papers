#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
TEMPLATE_DIR="$REPO_ROOT/templates/arxiv"
MANIFEST_SRC="$REPO_ROOT/01-lindelof-hypothesis/lean/lake-manifest.json"
FORMAL_PAPERS_REV="5db6070952aefa02768874818dcfe51087ffacb2"

usage() {
  cat <<'EOF'
Usage:
  scripts/new_paper.sh <NN-slug> <LeanModuleName>

Scaffolds a new paper directory with lean/ and paper/ (Markdown + arXiv LaTeX)
from templates/arxiv/ without overwriting existing directories.
EOF
}

if [[ $# -ne 2 ]]; then
  usage >&2
  exit 2
fi

NN_SLUG="$1"
LEAN_MOD="$2"

if [[ ! "$NN_SLUG" =~ ^[0-9]{2}-[a-z0-9-]+$ ]]; then
  echo "error: <NN-slug> must match ^[0-9]{2}-[a-z0-9-]+$ (got: $NN_SLUG)" >&2
  exit 2
fi

if [[ ! "$LEAN_MOD" =~ ^[A-Za-z][A-Za-z0-9_]*$ ]]; then
  echo "error: <LeanModuleName> must be a valid Lean module identifier (got: $LEAN_MOD)" >&2
  exit 2
fi

PAPER_DIR="$REPO_ROOT/$NN_SLUG"
if [[ -e "$PAPER_DIR" ]]; then
  echo "error: destination already exists; refusing to overwrite: $PAPER_DIR" >&2
  exit 1
fi

if [[ ! -f "$MANIFEST_SRC" ]]; then
  echo "error: reference lake-manifest.json missing at $MANIFEST_SRC" >&2
  exit 1
fi

SLUG="${NN_SLUG#[0-9][0-9]-}"
LEAN_DIR="$PAPER_DIR/lean"
LATEX_DIR="$PAPER_DIR/paper/latex"

mkdir -p "$LEAN_DIR" "$LATEX_DIR"

printf 'leanprover/lean4:v4.36.0\n' > "$LEAN_DIR/lean-toolchain"

cat > "$LEAN_DIR/lakefile.toml" <<EOF
name = "$LEAN_MOD"
defaultTargets = ["$LEAN_MOD"]
platformIndependent = true
enableArtifactCache = true
restoreAllArtifacts = true

[leanOptions]
pp.unicode.fun = true
autoImplicit = false
relaxedAutoImplicit = false
warn.sorry = true
warningAsError = true

[[require]]
name = "FormalPapers"
git = "https://github.com/google-deepmind/formal-papers.git"
rev = "$FORMAL_PAPERS_REV"

[[lean_lib]]
name = "$LEAN_MOD"
EOF

python3 - "$MANIFEST_SRC" "$LEAN_DIR/lake-manifest.json" "$LEAN_MOD" <<'PY'
import json
import sys
from pathlib import Path

data = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
data["name"] = sys.argv[3]
Path(sys.argv[2]).write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
PY

cat > "$LEAN_DIR/$LEAN_MOD.lean" <<EOF
module

public import Mathlib.Data.Nat.Prime.Basic

/-!
# $LEAN_MOD (\`$NN_SLUG\`)

Starter module for \`$NN_SLUG\`.

- **Status:** Scaffold initialized; formal proof TODO (see \`../../BACKLOG.md\`).
-/

public section

namespace MathPapers.$LEAN_MOD

/-- Smoke-test theorem confirming the shared Mathlib/PaperLib cache builds with zero \`sorry\`. -/
theorem scaffold_ready : Nat.Prime 2 :=
  Nat.prime_two

end MathPapers.$LEAN_MOD
EOF

cp "$TEMPLATE_DIR/main.tex" "$LATEX_DIR/main.tex"
cp "$TEMPLATE_DIR/references.bib" "$LATEX_DIR/references.bib"
cp "$TEMPLATE_DIR/paper.md" "$PAPER_DIR/paper/$SLUG.md"

SHARED_CACHE="${FORMAL_PAPERS_DIR:-$REPO_ROOT/../mathSuperAgent/corpus/formal-papers}"
if [[ -d "$SHARED_CACHE/.lake/packages" ]]; then
  "$SCRIPT_DIR/setup_lean_links.sh" "$SHARED_CACHE"
fi

echo "Scaffolded $PAPER_DIR (Lean module: $LEAN_MOD, Markdown: paper/$SLUG.md)."
