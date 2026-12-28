#!/usr/bin/env python3
# SPDX-License-Identifier: CC-BY-4.0
# Formula comparison adapted from Peter Hense's CC-BY-4.0 Farey fourth moment checks.
"""Compare the manuscript sources with the saved Lean audit.

Run with Python 3.11 or later. Each optional --pdf PATH uses Poppler to check
a rendered copy. The proof checks themselves run in lean/checks/verify.py.
"""
import argparse
from pathlib import Path
import re
import subprocess
import unicodedata

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
PAPER = PROJECT / "paper"
LEAN = PROJECT / "lean"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def proof_layout(source, start, end, heading, number):
    """Match proof boundaries and record the displayed equations in each proof."""
    proofs = []
    current = None
    for line_no, line in enumerate(source.splitlines(), 1):
        line = line.strip()
        if line.startswith(start):
            require(current is None, f"Nested proof at line {line_no}")
            current = []
        if current is not None:
            require(not re.match(heading, line), f"Heading inside a proof at line {line_no}")
            current.extend(re.findall(number, line))
        if line.endswith(end):
            require(current is not None, f"Unmatched proof ending at line {line_no}")
            proofs.append(current)
            current = None
    require(current is None and len(proofs) == source.count(start) == source.count(end),
            "Unmatched proof boundaries")
    return proofs


def mathematics(body, tex):
    md_proofs = proof_layout(body, "**Proof.**", r"$\square$", r"^#{1,6}\s", r"\\tag\{(\d+)\}")
    tex_proofs = proof_layout(tex, r"\begin{proof}", r"\end{proof}",
                              r"^\s*\\(?:sub)*section\b", r"\\label\{eq:(\d+)\}")
    require(md_proofs and md_proofs == tex_proofs, "Proof boundaries or their equations differ")
    displays = re.findall(r"^\$\$\n(.*?)\n\$\$$", body, re.M | re.S)
    rendered = re.findall(
        r"^\\begin\{equation\}\\label\{eq:(\d+)\}\n(.*?)\n\\end\{equation\}$"
        r"|^\\\[\n(.*?)\n\\\]$", tex, re.M | re.S)
    expected = [eq + "\n" + rf"\tag{{{n}}}" if n else plain for n, eq, plain in rendered]
    require(displays == expected and body.count("$$") == 2 * len(displays),
            "Display formulas or equation numbers differ")
    numbered = [int(n) for n, _, _ in rendered if n]
    require(numbered == list(range(1, len(numbered) + 1)), "Equation numbers out of order")
    inline = re.sub(r"^\$\$\n.*?\n\$\$$", "", body, flags=re.M | re.S).replace(r"$\square$", "")
    formulas = re.findall(r"\$([^$\n]+)\$", inline)
    require(inline.count("$") == 2 * len(formulas) and formulas == re.findall(r"\$([^$\n]+)\$", tex),
            "Inline formulas or delimiters differ")
    print(f"{len(md_proofs)} proofs, {len(displays)} displays ({len(numbered)} numbered), "
          f"{len(formulas)} inline formulas.")


def formal_scope(body, tex):
    results = (LEAN / "AbelNicolasErrors/Results.lean").read_text()
    structure = results.partition("structure Results : Prop where\n")[2].split("\n\n", 1)[0]
    fields = re.findall(r"^  (\w+) : ", structure, re.M)
    for name in ("future_integrable", "past_integrable", "forward_integrable",
                 "lag_formula", "equal_autocovariance", "short_windows_fail"):
        require(name in fields, f"Missing Results.{name}")
        require(f"`{name}`" in body and name.replace("_", r"\_") in tex,
                f"Check the manuscript coverage of Results.{name}")
    checks = LEAN / "checks"
    for path in checks.glob("*.lean"):
        source = path.read_text()
        if re.search(r"^#print axioms \S+$", source, re.M):
            require("set_option pp.privateNames true" in source, f"Hidden private names in {path}")
    output = (HERE / "Axioms.txt").read_text()
    roots = re.findall(r"^'([^']+)' depends on axioms:", output, re.M)
    replay = (checks / "Replay.lean").read_text()
    require(roots == re.findall(r"^  `(MathPapers\.[\w.]+)[,\]]$", replay, re.M),
            "The saved axiom report differs from the replay list")
    table = (HERE / "Modules.tsv").read_text().splitlines()
    require(table[0].split("\t")[1:-1] == roots, "Module columns differ from the axiom list")
    audit = (HERE / "Audit.md").read_text()
    match = re.search(r"Replayed (\d+) declarations from an empty kernel", audit)
    require(match, "Missing kernel replay count in Audit.md")
    count = int(match[1])
    block = output[output.index("'MathPapers.AbelNicolas.results_of_rh'"):].strip()
    standard = output.count("[propext, Classical.choice, Quot.sound]")
    phrases = (f"{len(fields)} fields", f"{len(table) - 1} local modules",
               f"{len(roots)} audited theorems, {standard} use exactly",
               f"{count:,} declarations", block)
    for source in (body, tex):
        for phrase in phrases:
            require(phrase in source, f"Manuscript differs from the audit for {phrase!r}")
    print(f"{len(fields)} fields, {len(roots)} audit entries, {count:,} replayed declarations.")
    return phrases


def check_pdf(path, phrases, urls):
    raw = subprocess.check_output(["pdftotext", "-layout", path, "-"], text=True)
    text = unicodedata.normalize("NFKC", raw)
    require("Paweł Nosal" in text and "Differentiating the covariance." in text,
            f"Missing author or proof paragraph in {path}")
    require(not any(s in text for s in ("??", "[?]", "�")), f"Unresolved text in {path}")
    compact = "".join(text.replace("-\n", "").split())
    for phrase in phrases:
        require("".join(phrase.split()) in compact, f"{path} differs from the audit for {phrase!r}")
    links = subprocess.check_output(["pdfinfo", "-url", path], text=True)
    require(set(re.findall(r"https://\S+", links)) == urls, f"URL mismatch in {path}")
    print(f"{path.name} passed the PDF text and link checks.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", action="append", type=Path, default=[])
    args = parser.parse_args()
    md = (PAPER / "abel-nicolas-errors.md").read_text()
    body, _, refs = md.partition("\n## References")
    tex = (PAPER / "latex/main.tex").read_text()
    bib = (PAPER / "latex/references.bib").read_text()
    mathematics(body, tex)
    phrases = formal_scope(body, tex)
    require("Paweł Nosal" in refs and r"Nosal, Pawe{\l}" in bib, "Check Nosal's given name")
    keys = re.findall(r"^@\w+\{([^,]+),", bib, re.M)
    ids = re.findall(r"^(\d+)\. ", refs, re.M)
    require(ids == list(map(str, range(1, len(keys) + 1))), "Reference numbers differ")
    citations = [(keys[int(n) - 1], loc) for n, loc in re.findall(r"\[(\d+), ([^\]]+)\]", body)]
    tex_cites = re.findall(r"\\citet\*?\[([^\]]+)\]\{(\w+)\}", tex)
    require(citations == [(key, loc.replace("--", "–")) for loc, key in tex_cites],
            "Citation keys or locators differ")
    urls = set(re.findall(r"\]\((https://[^)]+)\)", md))
    require(urls == set(re.findall(r"\\href\{(https://[^}]+)\}", tex + bib)), "Source URLs differ")
    print(f"{len(citations)} citations, {len(keys)} references, {len(urls)} distinct URLs.")
    for path in args.pdf:
        check_pdf(path, phrases, urls)


if __name__ == "__main__":
    main()
