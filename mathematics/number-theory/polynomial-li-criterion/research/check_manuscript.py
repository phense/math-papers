#!/usr/bin/env python3
# SPDX-License-Identifier: CC-BY-4.0
# Formula comparison adapted from Peter Hense's CC-BY-4.0 Abel and Nicolas checks.
"""Compare the manuscript sources with the saved Lean audit.

Run with Python 3.11 or later. Use --pdf PATH for each alternative PDF. The default is the
tracked manuscript. PDF checks use Poppler. The proof checks themselves run in lean/checks/verify.py.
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
    md_proofs = proof_layout(body, "**Proof", r"$\square$", r"^#{1,6}\s", r"\\tag\{(\d+)\}")
    tex_proofs = proof_layout(tex, r"\begin{proof}", r"\end{proof}",
                              r"^\s*\\(?:sub)*section\b", r"\\label\{eq:(\d+)\}")
    require(md_proofs and md_proofs == tex_proofs, "Proof boundaries or their equations differ")
    displays = re.findall(r"^\$\$\n(.*?)\n\$\$$", body, re.M | re.S)
    rendered = re.findall(
        r"^\\begin\{equation\}\\label\{eq:(\d+)\}\n(.*?)\n\\end\{equation\}$"
        r"|^\\\[\n(.*?)\n\\\]$", tex, re.M | re.S)
    expected = [eq + "\n" + rf"\tag{{{n}}}" if n else plain for n, eq, plain in rendered]
    # GitHub strips the backslash in the TeX cardinality symbol.
    expected = [formula.replace(r"\#", r"\mathop{\mathrm{card}}") for formula in expected]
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
    checks = LEAN / "checks"
    output = (checks / "Axioms.txt").read_text()
    roots = re.findall(r"^'([^']+)' (?:depends on|does not depend on)", output, re.M)
    commands = re.findall(r"^#print axioms (\S+)$", (checks / "Axioms.lean").read_text(), re.M)
    replayed = re.findall(r"^  `([\w.]+)[,\]]$", (checks / "Replay.lean").read_text(), re.M)
    table = (HERE / "Modules.tsv").read_text().splitlines()
    require(roots == commands == replayed == table[0].split("\t")[1:-1],
            "Axiom commands, saved output, replay and module table disagree")
    modules = [line.split("\t")[0] for line in table[1:]]
    library = ["PolynomialLiCriterion", *["PolynomialLiCriterion." + p.stem
               for p in (LEAN / "PolynomialLiCriterion").glob("*.lean")]]
    require(sorted(modules) == sorted(library), "Wrong local module table")
    audit = (HERE / "Audit.md").read_text()
    match = re.search(r"Replayed (\d+) declarations from an empty kernel", audit)
    require(match, "Missing record of the replay")
    count = int(match[1])
    standard = " ".join(output.split()).count("[propext, Classical.choice, Quot.sound]")
    sample = body.split("```text\n")[1].split("\n```")[0]
    entries = re.split(r"\n(?=')", sample)
    require(len(entries) == 10 and all(entry + "\n" in output for entry in entries),
            "Printed axiom entries disagree with Lean")
    require(output.count("megatheoremAx✝") == sample.count("megatheoremAx✝") == 2,
            "Check the two RH specializations")
    for name in re.findall(r"`([\w.]+)`", body):
        if name in {"propext", "Classical.choice", "Quot.sound", "RiemannHypothesis", "PolynomialLi"}:
            continue
        require("PolynomialLi." + name in roots, f"Unknown Lean name {name}")
    phrases = [f"{len(modules)} local modules", f"{len(roots)} named public declarations",
               f"{standard} use exactly", f"{count:,} declarations"]
    for source in (body, tex):
        for phrase in phrases:
            require(phrase in source, f"Stale audit figure {phrase!r}")
    print(f"{len(modules)} modules, {len(roots)} named declarations, {count:,} replayed.")
    return [*phrases, sample]


def compact(s):
    s = unicodedata.normalize("NFKC", s)
    return "".join(s.replace("-\n", "").replace(", and ", " and ").replace("’", "'").split())


def check_pdf(path, phrases, urls, citations, ids):
    raw = subprocess.check_output(["pdftotext", "-layout", path, "-"], text=True)
    require(not any(s in raw for s in ("??", "[?]", "�")), f"Unresolved text in {path}")
    before, _, refs = raw.partition("\nReferences\n")
    require(refs and re.findall(r"^\s*\[(\d+)\]", refs, re.M) == ids,
            f"Missing or reordered references in {path}")
    text = compact(before)
    for phrase in [*phrases, *citations]:
        require(compact(phrase) in text, f"Missing or altered text in {path}: {phrase!r}")
    links = subprocess.check_output(["pdfinfo", "-url", path], text=True)
    require(set(re.findall(r"https://\S+", links)) == urls, f"URL mismatch in {path}")
    fonts = subprocess.check_output(["pdffonts", path], text=True).splitlines()[2:]
    require(fonts and all(f.split()[-5] == "yes" and "Type 3" not in f for f in fonts),
            f"Check font embedding in {path}")
    print(f"{path.name} passed the PDF text, axiom, citation, link and font checks.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", action="append", type=Path, default=[])
    args = parser.parse_args()
    md = (PAPER / "polynomial-li-criterion.md").read_text()
    body, _, refs = md.partition("\n## References")
    tex = (PAPER / "latex/main.tex").read_text()
    bib = (PAPER / "latex/references.bib").read_text()
    date = re.search(r"^(\d{4}-\d\d-\d\d)$", body, re.M)[1]
    require(r"\date{" + date + "}" in tex, "Manuscript dates differ")
    require(not re.search(r"\\(?:[,!{}| ]|operatorname)|\$\*|\*\$", md), "Markdown math escape")
    mathematics(body, tex)
    phrases = formal_scope(body, tex)
    keys = re.findall(r"^@\w+\{([^,]+),", bib, re.M)
    ids = re.findall(r"^\[(\d+)\] ", refs, re.M)
    require(ids == list(map(str, range(1, len(keys) + 1))), "Reference numbers differ")
    authors = ["Li", "Bombieri and Lagarias", "Hense", "Voros", "Lagarias", "kenan.works",
               "Berend and Bilu", "Bergelson, Hindman and Strauss", "Schnell",
               "Bergelson, Leibman and Lesigne", "Apostol", "PaperLib contributors",
               "Mathlib Community", "Morley-Smith"]
    cites = re.findall(r"\[(\d+), ([^\]]+)\]", body)
    citations = [f"{authors[int(n)-1]} [{n}, {loc}]" for n, loc in cites]
    require(all(c in body for c in citations), "Missing citation author in Markdown")
    tex_cites = re.findall(r"\\citet\*?\[([^\]]+)\]\{(\w+)\}", tex)
    expected = [(keys[int(n) - 1], loc) for n, loc in cites]
    def locator(s):
        return s.replace("--", "–").replace(r"\S{}", "§").replace("``", "“").replace("''", "”")
    require(expected == [(key, locator(loc)) for loc, key in tex_cites],
            "Citation keys or locators differ")
    require(list(dict.fromkeys(k for k, _ in expected)) == keys, "Bibliography order changed")
    urls = set(re.findall(r"\]\((https://[^)]+)\)", md))
    direct = set(re.findall(r"\\href\{(https://[^}#]+)\}", tex + bib))
    dois = {"https://doi.org/" + d for d in re.findall(r"doi = \{([^}]+)\}", bib)}
    require(urls == direct | dois, "Source URLs differ")
    for target in re.findall(r"\]\((?!https://)([^)]+)\)", md):
        require((PAPER / target).is_file(), f"Missing local target {target}")
    print(f"{len(citations)} citations, {len(keys)} references, {len(urls)} distinct URLs.")
    for path in args.pdf or [PAPER / "polynomial-li-criterion.pdf"]:
        check_pdf(path, [date, *phrases], urls, citations, ids)


if __name__ == "__main__":
    main()
