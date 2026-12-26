"""Synchronize the standalone LaTeX appendix with the project sources."""
# SPDX-License-Identifier: CC-BY-4.0
import argparse
from pathlib import Path
import re
import textwrap

PAPER = Path(__file__).resolve().parent
APPENDIX = PAPER / "latex" / "appendices.tex"
SOURCES = ("python/jacobian.py", "python/verify.py", "python/licence.py",
           "python/test_licence.py", "lean/GeometricJacobians.lean",
           "research/Axioms.txt")
LEAN_ASCII = str.maketrans({
    "←": "<-", "·": ".", "→": "->", "↔": "<->", "≤": "<=", "≠": "!=",
    "∧": " /\\ ", "∨": " or ", "¬": "!", "∀": "forall", "∃": "exists",
    "⟨": "<", "⟩": ">", "₀": "0", "₁": "1", "∣": " dvd ", "∑": "sum",
    "ℤ": "Int", "ℕ": "Nat", "•": " smul ", "≃": " equiv ",
})


def synchronize():
    original = APPENDIX.read_text(encoding="utf-8")
    blocks = re.split(r"(\\begin\{verbatim\}\n|\\end\{verbatim\})", original)
    if len(blocks) != 4 * len(SOURCES) + 1:
        raise ValueError("unexpected number of appendix listings")
    for i, name in enumerate(SOURCES):
        if name.replace("_", r"\_") not in blocks[4*i]:
            raise ValueError(f"missing listing heading for {name}")
        source = (PAPER.parent / name).read_text(encoding="utf-8")
        if name.endswith(".lean"):
            source = source.translate(LEAN_ASCII)
        if name.endswith(".txt"):
            source = "\n".join(
                textwrap.fill(line, width=82, subsequent_indent="    ")
                for line in source.splitlines())
        if name.endswith(".py"):
            compile(source, name, "exec")
        for number, line in enumerate(source.splitlines(), 1):
            if not line.isascii() or len(line) > 82:
                raise ValueError(f"{name}:{number}: expected ASCII, max 82 columns")
        blocks[4*i + 2] = source.rstrip("\n") + "\n"
    return original, "".join(blocks)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    old, new = synchronize()
    if old != new:
        if args.check:
            raise SystemExit("Stale listings. Run python3 paper/listings.py.")
        APPENDIX.write_text(new, encoding="utf-8")
