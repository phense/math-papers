# Polynomial Sampling of Li Coefficients

Peter Hense (2026). *Polynomial Sampling of Li Coefficients*. Zenodo preprint, version 1.0.0. [DOI 10.5281/zenodo.25726878](https://doi.org/10.5281/zenodo.25726878) · [All versions](https://doi.org/10.5281/zenodo.25726877) · [aiXiv 2612.11789](https://aixiv.online/abs/2612.11789)

[PDF](paper/polynomial-li-criterion.pdf) · [Read online](paper/polynomial-li-criterion.md) · [LaTeX sources](paper/latex/main.tex) · [Lean package](lean/PolynomialLiCriterion.lean) · [All papers](https://github.com/phense/published-papers)

## What do square indices detect?

Eventual nonnegativity of $\lambda_{k^2}$ is equivalent to the Riemann hypothesis. The same test works at the positive values of every nonconstant integer polynomial $P$ with positive leading coefficient and a root modulo every integer $m>1$. This includes every such polynomial with $P(0)=0$.

If the hypothesis fails, put $M=\max_\rho |1-1/\rho|$ over the nontrivial zeros and let $D$ count the zeros attaining the maximum, with multiplicity. For every real $c<D$ there is an integer $B\ge1$ such that at least $\lfloor N/B\rfloor$ of any $N$ consecutive positive integers $k$ satisfy $P(k)>0$ and $\lambda_{P(k)}<-cM^{P(k)}$. This gives lower density at least $1/B$ in the parameter $k$. The two limit superiors in [Theorem 1](paper/polynomial-li-criterion.md#1-signs-at-polynomial-indices) recover the multiplicity and modulus.

$$
\limsup_{k\to\infty}\frac{-\lambda_{P(k)}}{M^{P(k)}}=D,\qquad
\limsup_{k\to\infty}\max(1,-\lambda_{P(k)})^{1/P(k)}=M.
$$

[Theorem 2](paper/polynomial-li-criterion.md#2-a-universal-test-for-reflected-multisets) characterizes the polynomials that work for every reflected multiset subject to the stated summability condition. A missing modulus gives a finite counterexample even when all points are nonreal and in the open critical strip. This necessity argument concerns the whole class. [Theorem 3](paper/polynomial-li-criterion.md#3-the-dominant-circle-and-the-remainder) gives the cluster set for a fixed family and arbitrary growing polynomial.

## Verify the proof

Install Git, [elan](https://github.com/leanprover/elan) and Python 3.11 or later. Run these commands from this directory. The [toolchain](lean/lean-toolchain) selects Lean 4.36.0 and the [manifest](lean/lake-manifest.json) pins the dependencies.

```sh
cd lean
lake build
lake env python3 -B checks/verify.py --jobs 12 --replay
cmp .lake/PolynomialLiCriterion.tsv ../research/Modules.tsv
```

The [verifier](lean/checks/verify.py) re-elaborates all 23 local modules in an empty directory, runs [fifteen statement comparisons](lean/checks/Statements.lean) and checks the [axiom lists](lean/checks/Axioms.txt) of 149 named declarations. The replay starts with an empty kernel at trust level zero and checks 72,791 declarations. The [audit](research/Audit.md) relates the formal statements to the paper.

The equivalences and quantitative implications use only the standard axioms of Lean. The [two additional corollaries](lean/PolynomialLiCriterion/Unconditional.lean) invoke PaperLib's axiom asserting the Riemann hypothesis. No finite set of positive observations proves that hypothesis.

## Reproduce the paper and figure

From the directory containing this guide, use Python 3.11 or later, [uv](https://docs.astral.sh/uv/), Poppler and Tectonic. Figure 1 illustrates a twelve-point obstruction for $P(k)=k^2+1$. The proof of the cancellation is [algebraic](lean/PolynomialLiCriterion/Polygon.lean).

```sh
python3 -B research/check_calculations.py
uv run paper/figures/generate_figures.py
out=$(mktemp -d)
(cd paper/latex && SOURCE_DATE_EPOCH=1798416000 FORCE_SOURCE_DATE=1 TZ=UTC tectonic --outdir "$out" main.tex)
cmp "$out/main.pdf" paper/polynomial-li-criterion.pdf
python3 -B research/check_manuscript.py --pdf "$out/main.pdf"
python3 -B research/build_html_source.py "$out/polynomial-li-criterion.zip"
```

The release used Tectonic 0.17.0. Other TeX bundles can change the PDF bytes. The sources also support pdfLaTeX and BibTeX. The aiXiv source ZIP includes the vector figure for print, the corresponding embedded PNG for LaTeXML and the repository license.

## Authorship and license

Peter Hense is the sole author and takes responsibility for the mathematics, formal proofs and manuscript. OpenAI Codex assisted with the research, proofs, Lean code, figure and drafting.

The author's original manuscript, figures, scripts, documentation and Lean proofs are licensed under [CC BY 4.0](../../../LICENSE). External dependencies retain their own licenses.
