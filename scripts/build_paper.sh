#!/usr/bin/env bash
set -euo pipefail

export PATH="/opt/homebrew/bin:/usr/local/bin:$PATH"

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
TEMPLATE_DIR="$REPO_ROOT/templates/arxiv"

usage() {
  cat <<'EOF'
Usage:
  scripts/build_paper.sh --test-template
  scripts/build_paper.sh <paper-dir>

Builds an arXiv-formatted LaTeX paper with tectonic in a clean temporary
directory and copies the resulting PDF to <paper-dir>/paper/<slug>.pdf.
EOF
}

if [[ $# -ne 1 ]]; then
  usage >&2
  exit 2
fi

if ! command -v tectonic >/dev/null 2>&1; then
  echo "error: tectonic not found on PATH ($PATH)" >&2
  exit 1
fi

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/math-papers-tex.XXXXXX")"
cleanup() {
  rm -rf "$TMP_DIR"
}
trap cleanup EXIT

verify_pdf() {
  local pdf_path="$1"
  if [[ ! -s "$pdf_path" ]]; then
    echo "error: compiled PDF missing or empty: $pdf_path" >&2
    exit 1
  fi
  local magic
  magic="$(LC_ALL=C head -c 5 "$pdf_path")"
  if [[ "$magic" != "%PDF-" ]]; then
    echo "error: output file is not a valid PDF ($pdf_path)" >&2
    exit 1
  fi
}

if [[ "$1" == "--test-template" ]]; then
  cp -R "$TEMPLATE_DIR/." "$TMP_DIR/"
  today="$(date +%Y-%m-%d)"
  python3 - "$TMP_DIR/main.tex" "$today" <<'PY'
import sys
from pathlib import Path
p = Path(sys.argv[1])
today = sys.argv[2]
p.write_text(p.read_text(encoding="utf-8").replace(r"\date{YYYY-MM-DD}", rf"\date{{{today}}}"), encoding="utf-8")
PY
  (cd "$TMP_DIR" && tectonic main.tex)
  verify_pdf "$TMP_DIR/main.pdf"
  bytes="$(wc -c < "$TMP_DIR/main.pdf" | tr -d ' ')"
  echo "Template smoke test passed: $TMP_DIR/main.pdf ($bytes bytes, cleaned on exit)."
  exit 0
fi

RAW_DIR="$1"
if [[ -d "$RAW_DIR" ]]; then
  PAPER_DIR="$(cd "$RAW_DIR" && pwd)"
elif [[ -d "$REPO_ROOT/$RAW_DIR" ]]; then
  PAPER_DIR="$(cd "$REPO_ROOT/$RAW_DIR" && pwd)"
else
  echo "error: paper directory not found: $RAW_DIR" >&2
  exit 1
fi

LATEX_DIR="$PAPER_DIR/paper/latex"
MAIN_TEX="$LATEX_DIR/main.tex"
if [[ ! -f "$MAIN_TEX" ]]; then
  echo "error: missing LaTeX entrypoint: $MAIN_TEX" >&2
  exit 1
fi

python3 - "$MAIN_TEX" <<'PY'
import re
import sys
from pathlib import Path

text = Path(sys.argv[1]).read_text(encoding="utf-8")
m = re.search(r"\\date\{([^}]*)\}", text)
if not m:
    print("error: main.tex must contain an explicit \\date{...} command", file=sys.stderr)
    sys.exit(1)
val = m.group(1).strip()
if not val or any(tok in val.upper() for tok in ("YYYY-MM-DD", "TODO", "TBD")):
    print(f"error: main.tex has placeholder or empty \\date{{{val}}}", file=sys.stderr)
    sys.exit(1)
PY

DIR_BASE="$(basename "$PAPER_DIR")"
SLUG="$(printf '%s' "$DIR_BASE" | sed -E 's/^[0-9]+-//')"
OUT_PDF="$PAPER_DIR/paper/$SLUG.pdf"

if [[ ! -f "$LATEX_DIR/arxiv.sty" ]]; then
  cp "$TEMPLATE_DIR/arxiv.sty" "$TMP_DIR/arxiv.sty"
fi
cp -R "$LATEX_DIR/." "$TMP_DIR/"

(cd "$TMP_DIR" && tectonic main.tex)
verify_pdf "$TMP_DIR/main.pdf"

mkdir -p "$PAPER_DIR/paper"
STAGE_PDF="$PAPER_DIR/paper/.${SLUG}.pdf.tmp.$$"
cp "$TMP_DIR/main.pdf" "$STAGE_PDF"
mv -f "$STAGE_PDF" "$OUT_PDF"

bytes="$(wc -c < "$OUT_PDF" | tr -d ' ')"
echo "Built $OUT_PDF ($bytes bytes)."
