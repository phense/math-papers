# The Mertens Function, Farey Discrepancies, and Li's Criterion Equivalent to the Riemann Hypothesis in Lean 4

Peter Hense (2026). *The Mertens Function, Farey Discrepancies, and Li's Criterion Equivalent to the Riemann Hypothesis in Lean 4*. Zenodo preprint, version 1.0.0. [DOI 10.5281/zenodo.25693988](https://doi.org/10.5281/zenodo.25693988) · [All versions](https://doi.org/10.5281/zenodo.25693987) · [aiXiv 2612.11472](https://aixiv.online/abs/2612.11472)

[PDF](paper/mertens-farey-li.pdf) · [Read online](paper/mertens-farey-li.md) · [LaTeX sources](paper/latex/main.tex) · [Lean package](lean/MertensFareyLi.lean) · [All papers](https://github.com/phense/published-papers)

The paper formalizes eleven equivalent criteria for the Riemann hypothesis (RH). Four concern Möbius sums and ordinary convergence, four compare the ranks and counting function of the positive Farey fractions, and three concern Li's coefficients with zeros counted according to their analytic multiplicities.

For example, write $A$ for the number of positive fractions and $\delta_i=r_i-i/A$ for the deviation of the fraction of rank $i$. The integral of the squared counting error exceeds $A\sum_i\delta_i^2$ by exactly $1/3$. Centering the counting error reduces this difference to $1/12$. Section 3 derives both constants by integrating between jumps.

## Verify the proof

Install Git, [elan](https://github.com/leanprover/elan) and Python 3.10 or later. Run these commands from this directory. The [toolchain](lean/lean-toolchain) selects Lean 4.36.0 and the [manifest](lean/lake-manifest.json) pins the external packages.

```sh
cd lean
lake build
lake env python3 -B checks/verify.py --jobs 12 --replay
```

The verification script re-elaborates all six local modules in an empty directory, expands the statements, checks every public axiom list and replays 70,285 required declarations in an empty kernel. The [verification record](research/Audit.md) maps the statements to the paper. Compare the [axiom lists](research/Axioms.txt) and the [dependency table](research/MertensFareyLi.tsv) with the output and `.lake/MertensFareyLi.tsv`.

| Result | Lean source |
|---|---|
| Möbius sums, abscissa of convergence and squarefree counting | [MertensBounds](lean/MertensFareyLi/MertensBounds.lean) |
| Farey identities and first and second moment tests | [FareyFranelLandau](lean/MertensFareyLi/FareyFranelLandau.lean) |
| Taylor coefficients, strict positivity and unbounded failure | [LiCriterion](lean/MertensFareyLi/LiCriterion.lean) |
| Equivalence of the twelve propositions, including RH | [Core](lean/MertensFareyLi/Core.lean#L45) |

Import `MertensFareyLi.Core` for the equivalence. All 82 declarations in the core and its local dependencies use only the standard axioms of Lean. The root also imports [fourteen corollaries](lean/MertensFareyLi/Unconditional.lean) that instantiate an additional PaperLib axiom asserting RH. The paper does not prove RH.

## Reproduce the calculations and PDF

From this directory, the first command checks exact finite identities. The second runs the [figure generator](paper/figures/generate_figures.py) with [uv](https://docs.astral.sh/uv/). The last command requires Poppler.

```sh
python3 -B research/check_identities.py
uv run paper/figures/generate_figures.py
python3 -B research/check_manuscript.py --pdf paper/mertens-farey-li.pdf
```

The sources include the vector figure. To build the PDF with TeX Live, run `python3 -B research/build_pdf.py`. The builder runs pdfLaTeX, BibTeX and two further pdfLaTeX passes before replacing the PDF. Add `--check` for a byte comparison without replacing it. The release used TeX Live 2026 with pdfTeX 1.40.29 and BibTeX 0.99e. Different TeX packages can change the bytes. With Tectonic and Poppler, `python3 -B research/build_pdf.py --check-tectonic` checks a temporary rendering.

## HTML source archive

For a standalone LaTeXML conversion, run the [source builder](research/build_html_source.py) from this paper's directory. It packages the LaTeX files, the license and a copy of the Markdown figure encoded for LaTeXML. The resulting HTML embeds Figure 1 directly. The print engines still use the original vector PDF.

```sh
work=$(mktemp -d)
python3 -B research/build_html_source.py "$work/source.zip"
unzip -q "$work/source.zip" -d "$work/source"
(cd "$work/source" && latexmlc --format=html5 --dest=html/index.html main.tex)
```

## Authorship and license

Peter Hense is the sole author and takes responsibility for the mathematics, formal proofs and manuscript. AI coding agents assisted with the proofs, verification scripts and drafting.

The author's original manuscript, figures, scripts, documentation and Lean proofs are licensed under [CC BY 4.0](../../../LICENSE). External dependencies retain their own licenses.
