#!/usr/bin/env python3
# SPDX-License-Identifier: CC-BY-4.0
"""Build or verify the Farey fourth-moment PDF in an isolated directory.

By default, replace the tracked PDF with a validated pdfLaTeX build.
Both check modes leave the tracked PDF unchanged.
"""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PAPER = HERE.parent / "paper"
TARGET = PAPER / "farey-fourth-moment.pdf"


def tex_path():
    """Find a complete pdfLaTeX and BibTeX installation for TeX subprocesses."""
    path = os.environ.get("PATH", os.defpath)
    if all(shutil.which(name, path=path) for name in ("pdflatex", "bibtex")):
        return path
    dirs = [Path("/Library/TeX/texbin")]
    for root in (Path.home() / "Library/TinyTeX", Path.home() / ".TinyTeX",
                 HERE.parent / ".lake/TinyTeX"):
        dirs.extend(sorted((root / "bin").glob("*")))
    for directory in dirs:
        if all(shutil.which(name, path=str(directory)) for name in ("pdflatex", "bibtex")):
            return str(directory) + os.pathsep + path
    raise SystemExit("The tracked edition requires pdflatex and bibtex. Add the TeX Live bin "
                     "directory to PATH or use --check-tectonic for a separate typesetting check.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="require a byte-identical pdfLaTeX build")
    mode.add_argument("--check-tectonic", action="store_true",
                      help="check the Tectonic rendering without comparing bytes")
    args = parser.parse_args()
    if args.check and not TARGET.is_file():
        raise SystemExit(f"Missing comparison PDF: {TARGET}")
    required = ["pdftotext", "pdfinfo", "tectonic" if args.check_tectonic else "pdffonts"]
    missing = [name for name in required if not shutil.which(name)]
    if missing:
        raise SystemExit("Missing programs on PATH: " + ", ".join(missing))
    env = os.environ.copy()
    if args.check_tectonic:
        commands = [["tectonic", "--keep-logs", "main.tex"]]
    else:
        env["PATH"] = tex_path()
        tex = ["pdflatex", "-halt-on-error", "-interaction=nonstopmode", "-file-line-error", "main"]
        commands = [tex, ["bibtex", "main"], tex, tex]
    cache = HERE.parent / "lean/.lake"
    cache.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="farey-fourth-tex-", dir=cache) as tmp:
        work = Path(tmp)
        for file in ("arxiv.sty", "main.tex", "references.bib",
                     "figures/interior-mass.pdf", "figures/opposite-sides.pdf"):
            (work/file).parent.mkdir(exist_ok=True)
            shutil.copyfile(PAPER/"latex"/file, work/file)
        date = re.search(r"\\date\{([0-9-]+)\}", (work/"main.tex").read_text())[1]
        epoch = datetime.fromisoformat(date).replace(tzinfo=timezone.utc).timestamp()
        env.update(SOURCE_DATE_EPOCH=str(int(epoch)), FORCE_SOURCE_DATE="1", TZ="UTC")
        for command in commands:
            result = subprocess.run(command, cwd=work, env=env, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                raise SystemExit(result.stdout)
        for file in ("main.log", "main.blg"):
            for line in (work/file).read_text().splitlines():
                if re.search(r"Warning|Overfull|Underfull|^!|^Error|Missing character", line):
                    raise SystemExit(line)
        pdf = work/"main.pdf"
        check = subprocess.run([sys.executable, "-B", HERE/"check_manuscript.py", "--pdf", pdf])
        if check.returncode:
            raise SystemExit(check.returncode)
        if args.check_tectonic:
            print("Tectonic rendering passed. No byte comparison was performed.")
            return
        text = subprocess.check_output(["pdftotext", "-layout", pdf, "-"], text=True)
        if re.search(r"[\x00-\x08\x0b\x0e-\x1f]", text) or not set("≪⌊⌋∫∑✝") <= set(text):
            raise SystemExit("Check the math font encoding and axiom symbol")
        fonts = subprocess.check_output(["pdffonts", pdf], text=True).splitlines()[2:]
        if not fonts or any(line.split()[-5:-2] != ["yes"] * 3 for line in fonts):
            raise SystemExit("Expected embedded and subsetted fonts with Unicode maps")
        result = pdf.read_bytes()
        print(f"{len(fonts)} embedded fonts, {len(result)} bytes, SHA-256 {sha256(result).hexdigest()}")
        if args.check:
            if result != TARGET.read_bytes():
                raise SystemExit("PDF bytes differ. Check the source files and the TeX distribution.")
            print("Rebuilt PDF is byte-identical.")
        else:
            pdf.replace(TARGET)
            print(f"Wrote {TARGET}")


if __name__ == "__main__":
    main()
