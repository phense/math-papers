#!/usr/bin/env python3
# SPDX-License-Identifier: CC-BY-4.0
"""Package the LaTeX sources with a self-contained Figure 1 for LaTeXML."""

import argparse
from base64 import b64encode
from hashlib import sha256
from pathlib import Path
import re
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

PROJECT = Path(__file__).resolve().parents[1]
PAPER = PROJECT / "paper"
LATEX = PAPER / "latex"


def figure_binding():
    """Give LaTeXML the published PNG without relying on an HTML asset path."""
    md = (PAPER / "mertens-farey-li.md").read_text(encoding="utf-8")
    match = re.search(r"^!\[([A-Za-z0-9 -]+)\]\(figures/farey-jumps\.png\)$", md, re.M)
    if not match:
        raise SystemExit("Check the alternative text for Figure 1")
    png = (PAPER / "figures/farey-jumps.png").read_bytes()
    if not png.startswith(b"\x89PNG\r\n\x1a\n"):
        raise SystemExit("Expected the PNG for Figure 1")
    encoded = b64encode(png).decode("ascii")
    # TeX comments suppress the spaces that line endings would add to the URI.
    body = "%\n".join(encoded[i:i+104] for i in range(0, len(encoded), 104))
    return (r"""% SPDX-License-Identifier: CC-BY-4.0
% Figure 1 for the LaTeXML conversion. The PNG is identical to the Markdown figure.
\renewcommand{\FareyGraphic}[1]{%
  \lxWithAnnotation{%
    :description={""" + match[1] + r"""},%
    :imagewidth=574,:imageheight=240,%
    :imagesrc={data:image/png;base64,%
""" + body + "}}{#1}}\n").encode("ascii")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new source ZIP to create")
    output = parser.parse_args().output
    if output.suffix != ".zip" or output.exists():
        parser.error("Choose a new .zip file")
    files = {f: (LATEX / f).read_bytes() for f in (
        "arxiv.sty", "main.tex", "references.bib", "figures/farey-jumps.pdf",
    )}
    files["LICENSE"] = (PROJECT.parents[2] / "LICENSE").read_bytes()
    files["figures/farey-jumps-html.tex"] = figure_binding()
    if b"figures/farey-jumps-html.tex" not in files["main.tex"]:
        raise SystemExit("Missing LaTeXML hook in main.tex")
    with ZipFile(output, "x") as archive:
        for name, data in sorted(files.items()):
            info = ZipInfo(name, (2026, 12, 27, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    print(sha256(output.read_bytes()).hexdigest(), output)


if __name__ == "__main__":
    main()
