#!/usr/bin/env python3
# SPDX-License-Identifier: CC-BY-4.0
"""Compare the Paper 05 editions, formal inventory and verbatim Lean transcripts.

Run with Python 3.10 or later. Optional --pdf paths enable Poppler checks.
This checks transcription. The mathematical review and the Lean replay are separate.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import unicodedata

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
PAPER = PROJECT / "paper"
LATEX = PAPER / "latex"
SLUG = "mertens-farey-li"
AUTHORS = {
    "Apostol": "Apostol", "Littlewood": "Littlewood", "Landau": "Landau",
    "FormalPapers": "PaperLib contributors", "Franel": "Franel", "Li": "Li",
    "BL": "Bombieri and Lagarias", "Bulka": "Bulka", "Niedzielski": "Niedzielski",
    "MV": "Montgomery and Vaughan", "Mikolas": "Mikolás", "Park": "Park",
    "Keiper": "Keiper", "Lagarias": "Lagarias",
}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def compare(left, right, what):
    require(len(left) == len(right), f"{what} counts differ ({len(left)}, {len(right)})")
    for number, (a, b) in enumerate(zip(left, right), 1):
        require(a == b, f"{what} {number} differs\n{a}\n{b}")


def math_checks(md, tex):
    displays = re.findall(r"^\$\$\n(.*?)\n\$\$$", md, re.M | re.S)
    require(md.count("$$") == 2 * len(displays), "Check display delimiters")
    numbered = re.findall(r"^\\tag\{(\d+)\}$", md, re.M)
    compare(numbered, list(map(str, range(1, 39))), "Equation number")
    in_tex = re.findall(
        r"^\\begin\{equation\}\\label\{eq:(\d+)\}\n(.*?)\n\\end\{equation\}$"
        r"|^\\\[\n(.*?)\n\\\]$", tex, re.M | re.S)
    compare(displays, [f"{eq}\n\\tag{{{n}}}" if n else plain for n, eq, plain in in_tex],
            "Display")
    require(len(in_tex) == tex.count(r"\begin{equation}") + tex.count("\n\\[\n"),
            "Unmatched TeX display")
    require(set(re.findall(r"\\eqref\{eq:(\d+)\}", tex)) <= set(numbered), "Missing equation")
    require(md.count(r"$\square$") == tex.count(r"\end{proof}") ==
            tex.count(r"\begin{proof}") == 8, "Mismatched proof endings")
    md = md.replace(r"$\square$", "")
    inline = re.findall(r"(?<!\$)\$([^$\n]+)\$(?!\$)", md)
    compare(inline, re.findall(r"\$([^$\n]+)\$", tex.replace(r"$^\prime$", "′")), "Inline formula")
    require(md.count("$") == 2 * len(inline) + 4 * len(displays), "Unpaired dollar sign")
    print(f"{len(displays)} displays ({len(numbered)} numbered), {len(inline)} inline formulas.")
    return numbered


def references(md, refs, tex, bib):
    keys = re.findall(r"^@\w+\{([^,]+),", bib, re.M)
    compare(keys, list(AUTHORS), "Bibliography key")
    ids = list(map(str, range(1, len(keys) + 1)))
    compare(re.findall(r"^\[(\d+)\] ", refs, re.M), ids, "Reference number")
    cites = list(re.finditer(r"\[(\d+), ([^\]\n]+)\]", md))
    require({m[1] for m in cites} == set(ids), "Missing or uncited reference")
    for m in cites:
        author = AUTHORS[keys[int(m[1]) - 1]]
        require(md.endswith(author + " ", 0, m.start()), f"Expected {author} before {m[0]}")
    cited = re.findall(r"\\citet\[([^\]]+)\]\{(\w+)\}", tex)
    compare([(keys[int(m[1])-1], m[2]) for m in cites],
            [(key, loc.replace(r"\S", "§").replace("{}", "").replace("--", "–")
              .replace(r"$^\prime$", "′")) for loc, key in cited], "Citation and locator")
    md_urls = re.findall(r"\]\((https?://[^)]+)\)", refs)
    tex_urls = re.findall(r"\\href\{(https?://[^}]+)\}", bib)
    tex_urls += ["https://doi.org/" + doi for doi in re.findall(r"doi = \{([^}]+)\}", bib)]
    compare(sorted(u.partition("#")[0] for u in md_urls), sorted(tex_urls), "Reference URL")
    def title_words(s):
        # Remove case protection, TeX accents and Markdown math delimiters.
        s = re.sub(r"""\\(?:['^~"\x60]|c )""", "", s.replace(r"\&", "&"))
        s = "".join(c for c in unicodedata.normalize("NFKD", s) if not unicodedata.combining(c))
        return re.findall(r"[a-z0-9]+", s.lower().replace("{", "").replace("}", ""))

    entries = re.split(r"(?m)^\[\d+\] ", refs)[1:]
    records = re.split(r"(?m)^@\w+\{", bib)[1:]
    for key, entry, record in zip(keys, entries, records, strict=True):
        title = re.search(r"\[([^\]]+)\]\(", entry)[1]
        bibtitle = re.search(r"(?s)title = \{(.*?)\},\n", record)[1]
        compare(title_words(title), title_words(bibtitle), f"Title of {key}")
        year = re.search(r"year = \{([^}]+)\}", record)[1]
        require(year in entry, f"Year of {key} differs")
        author = re.search(r"author = \{(.*)\},", record)[1]
        persons = [p.split(", ", 1) for p in author.split(" and ")]
        compare(title_words(entry.split("[", 1)[0]),
                title_words(" and ".join(" ".join(reversed(p)) for p in persons)),
                f"Author of {key}")
        for field in ("volume", "number", "pages", "journal", "series", "publisher"):
            match = re.search(r"^  " + field + r" = \{(.*?)\},", record, re.M)
            if match:
                value = match[1].replace("--", "–")
                if field == "number":
                    value = "no. " + value
                require(" ".join(title_words(value)) in " ".join(title_words(entry)),
                        f"{field} of {key} differs")
        links = re.findall(r"\]\((https?://[^)]+)\)", entry)
        urls = re.findall(r"\\href\{(https?://[^}]+)\}", record)
        urls.extend("https://doi.org/" + d for d in re.findall(r"doi = \{([^}]+)\}", record))
        compare(sorted(u.partition("#")[0] for u in links), sorted(urls), f"Source of {key}")
    pin = next(p["rev"] for p in json.loads((PROJECT/"lean/lake-manifest.json").read_text())
               ["packages"] if p["name"] == "FormalPapers")
    require(pin in bib and pin in refs and pin in (PROJECT/"lean/lakefile.toml").read_text(),
            "FormalPapers revision mismatch")
    # Both editions can agree on a truncated range. Check the reviewed source links too.
    audit = (HERE / "Audit.md").read_text()
    anchors = re.findall(rf"formal-papers/blob/{pin}/PaperLib/[^)]+/([^/()]+\.lean#L[\dL-]+)\)", audit)
    for locator, key in cited:
        if key == "FormalPapers":
            match = re.fullmatch(r"(\w+\.lean), lines? (\d+(?:--\d+)?)", locator)
            require(match, f"Invalid PaperLib locator: {locator}")
            anchor = match[1] + "#L" + match[2].replace("--", "-L")
            require(anchor in anchors, f"PaperLib locator differs from the kernel audit: {locator}")
    print(f"{len(keys)} references, {len(cites)} textual citations, {len(tex_urls)} source links.")
    return [AUTHORS[keys[int(m[1])-1]] + " " + m[0] for m in cites]


def evidence(md, tex):
    transcript = (HERE / "Axioms.txt").read_text()
    excerpt = md.split("```text\n")[1].split("\n```")[0]
    entries = re.findall(r"^'[^']+' depends on axioms: \[[^\]]+\]", excerpt, re.M)
    require(len(entries) == 2 and "\n".join(entries) == excerpt and
            all(line in transcript for line in entries), "Lean excerpt differs from transcript")
    rendered = tex.split(r"\ttfamily\raggedright")[1].split(r"\end{minipage}")[0].strip()
    rendered = (rendered.replace(r"\textquotesingle{}", "'").replace(r"\hspace*{0.6em}", " ")
                .replace(r"\\", "").replace(r"\_", "_").replace(r"\leanPrivate{}", "✝"))
    require(rendered == excerpt, "TeX and Markdown axiom excerpts differ")
    roots = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]", transcript, re.M)
    rows = [s.split("\t") for s in (HERE/"MertensFareyLi.tsv").read_text().splitlines()]
    names = [name for name, _ in roots]
    compare(names, rows[0][1:-1], "Audit column")
    replay = (PROJECT/"lean/checks/Replay.lean").read_text()
    compare(names, re.findall(r"^  \x60(MathPapers\.MertensFareyLi\.[\w.]+)[,\]]$", replay, re.M),
            "Replay declaration")
    require(len(names) == len(set(names)) and all(len(r) == len(names)+2 for r in rows),
            "Duplicate name or invalid module map")
    lean = PROJECT/"lean"
    files = [lean/"MertensFareyLi.lean", *(lean/"MertensFareyLi").rglob("*.lean")]
    sources = {".".join(p.relative_to(lean).with_suffix("").parts): p for p in files}
    compare(sorted(r[0] for r in rows[1:]), sorted(sources), "Audit module")
    for module, *counts, imports in rows[1:]:
        direct = re.findall(r"^(?:public )?import (\S+)", sources[module].read_text(), re.M)
        compare(imports.split(), list(dict.fromkeys(direct)), f"Direct import of {module}")
        require(all(c == "-" or c.isdecimal() for c in counts), "Invalid declaration count")
    canonical = next(r for r in rows if r[0] == "MertensFareyLi.Unconditional")
    total = 0
    for i, (name, value) in enumerate(roots, 1):
        expected = "propext, Classical.choice, Quot.sound"
        special = name.startswith("MathPapers.MertensFareyLi.Unconditional.")
        if special:
            total += 1
            expected += ", PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx✝"
        require(value.split() == expected.split(), f"Unexpected axiom list for {name}")
        require(canonical[i] == ("1" if special else "-"), f"Canonical import for {name}")
    for text in (f"{len(names)} public declarations", f"{len(names)-total} standard declarations"):
        require(text in md and text in tex, "Missing count " + text)
    count = re.search(r"Replayed (\d+) declarations", (HERE/"Audit.md").read_text())[1]
    require(f"{int(count):,} required declarations" in md, "Kernel count differs")
    rows_md = [[c.strip(" `") for c in row.strip("|").split("|")]
               for row in md.splitlines() if row.startswith("| ") and "---" not in row]
    tabular = tex.split(r"\begin{tabular}", 1)[1].split(r"\end{tabular}", 1)[0]
    tabular = re.sub(r"\\texttt\{([^}]+)\}", r"\1", tabular)
    rows_tex = [row[:-2].strip().split(" & ") for row in tabular.splitlines() if row.endswith(r"\\")]
    compare(rows_md, rows_tex, "Module table")
    compare(rows_md[0], ["Module", "Definitions", "Theorems and lemmas", "Axioms"], "Column")
    compare(sorted(r[0] for r in rows_md[1:-1]), sorted(k.split(".")[-1] for k in sources),
            "Table module")
    found, defs, theorems = [], 0, 0
    for group, d, t, flags in rows_md[1:-1]:
        module = "MertensFareyLi"
        if group != module:
            module += "." + group
        source = sources[module].read_text()
        decls = re.findall(r"^(?:@\[[^]]+\] |noncomputable )*(def|theorem|lemma) (\S+)",
                           source, re.M)
        nd = sum(kind == "def" for kind, _ in decls)
        expected = "Re-exports" if group == "MertensFareyLi" else (
            "Standard plus RH" if group == "Unconditional" else "Standard")
        require([d, t, flags] == [str(nd), str(len(decls)-nd), expected],
                f"Inventory differs for {group}")
        if decls:
            namespace = re.findall(r"^namespace (\S+)$", source, re.M)
            require(len(namespace) == 1, f"Unexpected namespace in {group}")
            group_names = [namespace[0]+"."+name for _, name in decls]
            checks = (lean/"checks"/(group+".lean")).read_text()
            compare(group_names, re.findall(r"^#print axioms (\S+)$", checks, re.M), "Axiom query")
            found.extend(group_names)
        defs += nd
        theorems += len(decls)-nd
    compare(names, found, "Public declaration")
    compare(rows_md[-1], ["Total", str(defs), str(theorems), f"{len(names)} declarations"], "Total")
    print(f"{defs} definitions, {theorems} theorems and lemmas, {total} RH corollaries.")
    return excerpt


def body_check(md, tex):
    """Compare the entire body after undoing cross-references and formatting."""
    a = md[md.index("## 1. "):]
    b = tex[tex.index(r"\section{"):].partition(r"\clearpage")[0]
    compare(re.findall(r"^##+ (\d+(?:\.\d+)?)\. ", a, re.M),
            re.findall(r"\\label\{sec:([\d.]+)\}", b), "Section label")
    compare(re.findall(r"^\*(Figure|Table) (\d+)\. ", a, re.M),
            [("Figure" if kind == "fig" else "Table", n)
             for kind, n in re.findall(r"\\label\{(fig|tab):(\d+)\}", b)], "Caption label")
    labels = re.findall(r"\\label\{([^}]+)\}", tex)
    require(len(labels) == len(set(labels)), "Duplicate LaTeX label")
    require(set(re.findall(r"\\(?:eqref|ref)\{([^}]+)\}", tex)) <= set(labels),
            "Unresolved cross-reference")
    a = re.sub(r"^##+ [\d.]+ ", "", a, flags=re.M)
    b = re.sub(r"\\(?:sub)?section\{([^}]+)\}\\label\{[^}]+\}", r"\1", b)
    a = re.sub(r"^\$\$\n.*?\n\$\$$", " DISPLAY ", a, flags=re.S | re.M)
    b = re.sub(r"^\\begin\{equation\}.*?\\end\{equation\}$|^\\\[\n.*?\n\\\]$",
               " DISPLAY ", b, flags=re.S | re.M)
    a = re.sub(r"^```text.*?^```$", " AXIOMS ", a, flags=re.M | re.S)
    b = re.sub(r"\\begin\{center\}.*?\\end\{center\}", " AXIOMS ", b, flags=re.S)
    a = re.sub(r"^\|.*$", "", a, flags=re.M)
    b = re.sub(r"\\begin\{tabular\}.*?\\end\{tabular\}", "", b, flags=re.S)
    figures = re.findall(r"^!\[.*?\]\((figures/[-a-z]+)\.png\)$", a, re.M)
    compare(figures, re.findall(r"\\includegraphics\[[^\]]+\]\{(figures/[-a-z]+)\.pdf\}", b),
            "Figure file")
    for f in figures:
        require((PAPER/(f+".png")).is_file() and (LATEX/(f+".pdf")).is_file(), "Missing " + f)
    a = re.sub(r"^!\[.*$", "", a, flags=re.M)
    a = re.sub(r"^\*(?:Figure|Table) \d+\. (.*)\*$", r"\1", a, flags=re.M)
    b = re.sub(r"\\begin\{(?:figure|table)\}.*?\\caption\{\\small (.*?)\}\\label\{[^}]+\}\n"
               r"\\end\{(?:figure|table)\}", r"\1", b, flags=re.S)
    a = re.sub(r"\[([^\[\]\n]+)\]\([^)]+\)", r"\1", a)
    b = re.sub(r"\\href\{[^}]+\}\{([^}]+)\}", r"\1", b)
    a = re.sub(r"\[(\d+), [^\]\n]+\]", "", a)
    b = re.sub(r"\\citet\[.*?\]\{(\w+)\}", lambda m: AUTHORS[m[1]] + " ", b)
    b = re.sub(r"\\eqref\{eq:(\d+)\}", r"(\1)", b)
    b = re.sub(r"~\\ref\{[a-z]+:([\d.]+)\}", r" \1", b)
    a = re.sub(r"^\d+\. ", "", a, flags=re.M)
    b = re.sub(r"\\begin\{(theorem|proposition)\}\[(.*?)\]\\label\{thm:(\d+\.\d+)\}",
               lambda m: f"{m[1].title()} {m[3]} ({m[2]}).", b)
    b = re.sub(r"\\end\{(?:theorem|proposition|proof|enumerate)\}|\\begin\{enumerate\}|\\item ", "", b)
    b = b.replace(r"\begin{proof}", "Proof.")
    a = a.replace(r"$\square$", "").replace("**", "").replace("`", "")
    b = re.sub(r"\\text(?:bf|tt)\{([^{}]*)\}", r"\1", b).replace(r"\_", "_").replace(r"\#", "#")
    b = b.replace("--", "–").replace(r"\newpage", "")
    compare(a.split(), b.replace("~", " ").split(), "Body word")
    require(figures == ["figures/farey-jumps"], "Expected the jump figure")
    print("Prose, headings, the figure and all captions agree.")


def pdf_check(pdf, tags, cites, excerpt, date):
    raw = subprocess.check_output(["pdftotext", "-layout", pdf, "-"], text=True)
    require("??" not in raw and "\ufffd" not in raw, "Unresolved PDF reference or character")
    text = unicodedata.normalize("NFKC", raw)
    text = re.sub(r"([a-zA-Z])-\n\s*([a-zA-Z])", r"\1\2", text)
    compact = lambda s: "".join(s.split())
    manuscript = (PAPER/(SLUG+".md")).read_text()
    table = [s.replace("|", "").replace("`", "") for s in manuscript.splitlines()
             if s.startswith("| ") and "---" not in s]
    titles = re.findall(r"^\*\*((?:Theorem|Proposition) [\d.]+ .*?\.)\*\*", manuscript, re.M)
    refs = re.findall(r"^\[(\d+)\] ", manuscript, re.M)
    rendered_refs = re.findall(r"^\s*\[(\d+)\] [A-Z]", text.split("References\n")[-1], re.M)
    compare(refs, rendered_refs, "Rendered references")
    require(len(titles) == 8 and len(table) == 8, "Missing proof or audit table")
    title = manuscript.splitlines()[0][2:]
    audit = re.search(r"It replayed the union of .*?the originals\.", manuscript)
    require(audit, "Missing replay report")
    rendered = compact(text.replace("’", "'"))
    urls = subprocess.check_output(["pdfinfo", "-url", pdf], text=True)
    links = set(re.findall(r"https?://\S+", urls))
    listed = set(re.findall(r"\]\((https?://[^)#]+)", manuscript))
    compare(sorted(listed), sorted(links), "Rendered URL")
    for item in (date, "First version 2026-12-11", title, "Peter Hense", *titles, *cites,
                 excerpt, *table, "AI assistance.", "Figure 1:", "Table 1:", audit[0]):
        require(compact(item) in rendered, f"{pdf} missing {item}")
    # A fixed pitch keeps the right margin distinct from a long equation.
    # Split at actual newlines. Some older TeX fonts use other control characters.
    aligned = subprocess.check_output(["pdftotext", "-layout", "-fixed", "5", pdf, "-"], text=True)
    numbers = [m[1] for line in aligned.split("\n") if (m := re.search(r" {2,}\((\d+)\) *$", line))]
    compare(numbers, tags, "Rendered equation number")
    pages = [p for p in raw.split("\f") if p.strip()]
    require(date in pages[0] and "Preprint" not in pages[0].lstrip().split("\n")[0],
            "Expected a dated title page without a running header")
    for n, page in enumerate(pages[1:], 2):
        header = page.lstrip().split("\n")[0]
        require("Preprint" in header and date in header, f"Missing running date on page {n}")
    print(f"{pdf.name} has {len(pages)} pages. Equation tags, citations, URLs, dates and audit passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", nargs="+", type=Path, default=[])
    args = parser.parse_args()
    source = (PAPER/(SLUG+".md")).read_text()
    tex = (LATEX/"main.tex").read_text()
    bib = (LATEX/"references.bib").read_text()
    for line in source.splitlines():
        if line.startswith(("*Figure ", "*Table ")) or re.match(r"^\[\d+\] ", line):
            require("$" not in re.sub(r"\$`[^`$\n]+`\$", "", line), "Protect math in " + line)
    md, refs = re.sub(r"\$`([^`$\n]+)`\$", r"$\1$", source).split("\n## References\n")
    for path in re.findall(r"\]\((?!https?://)([^)#]+)", source):
        # The candidate PDF can be the first build from a source-only checkout.
        if args.pdf and path == SLUG + ".pdf":
            continue
        require((PAPER/path).is_file(), "Missing linked file " + path)
    for path in ("arxiv.sty", "figures/farey-jumps.pdf"):
        require((LATEX/path).is_file(), "Missing TeX input " + path)
    require(not re.search(r"\\operatorname|\\[,!;{}| :#]|\$\*|\*\$", source), "Check GitHub math")
    title, author, date = md.split("\n\n")[:3]
    require("First version 2026-12-11" in date and "First version 2026-12-11" in tex,
            "Missing initial date")
    date = date.split()[0]
    require(re.fullmatch(r"\d{4}-\d\d-\d\d", date), "Missing date")
    for key, value in (("title", title[2:]), ("author", author.strip("*")), ("date", date)):
        require("\\" + key + "{" + value + "}" in tex, "Mismatch in " + key)
    for key, marker in (("subjclass", "**MSC 2020**"), ("keywords", "**Keywords**")):
        field = md.split(marker, 1)[1].splitlines()[0].strip()
        require("\\" + key + "{" + field + "}" in tex, "Metadata mismatch in " + key)
    abstract = md.split("## Abstract\n\n")[1].split("\n\n")[0]
    require("\\begin{abstract}\n"+abstract+"\n\\end{abstract}" in tex, "Abstract differs")
    tags = math_checks(md, tex)
    cites = references(md, refs, tex, bib)
    excerpt = evidence(md, tex)
    body_check(md, tex)
    for pdf in args.pdf:
        pdf_check(pdf, tags, cites, excerpt, date)


if __name__ == "__main__":
    main()
