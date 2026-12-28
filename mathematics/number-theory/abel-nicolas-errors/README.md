# Recovering the Nicolas Error from the Abel Remainder

Peter Hense (2026). *Recovering the Nicolas Error from the Abel Remainder*. Zenodo preprint, version 1.0.0. [DOI 10.5281/zenodo.25722315](https://doi.org/10.5281/zenodo.25722315) · [All versions](https://doi.org/10.5281/zenodo.25722314) · [aiXiv 2612.11786](https://aixiv.online/abs/2612.11786)

[PDF](paper/abel-nicolas-errors.pdf) · [Read online](paper/abel-nicolas-errors.md) · [LaTeX sources](paper/latex/main.tex) · [Lean package](lean/AbelNicolasErrors.lean) · [All papers](https://github.com/phense/published-papers)

## What can one recover from the other error?

The prime count and Chebyshev's theta function both jump at primes. The jumps cancel in the Abel remainder. The product in Nicolas's criterion still jumps. Under the Riemann hypothesis, the centered and scaled errors have limiting profiles with the same frequencies and amplitudes. An exponential integral changes the phase of each frequency by exactly the amount needed to pass between the two profiles.

Write $u=\log x$. For the counting profile $A$ and the product profile $B$, the two exact formulas are

$$
\begin{aligned}
B(u)&=A(u)-\int_0^\infty e^{-t/2}A(u+t)dt,\\
A(u)&=B(u)-\int_0^\infty e^{-t/2}B(u-t)dt.
\end{aligned}
$$

The [weighted arithmetic formulas](paper/abel-nicolas-errors.md#11-recovery-on-the-arithmetic-domain) keep the past within the domain of the product. For a fixed starting time and sufficiently large $u$, the errors are at most $8u^4e^{-u/2}$ and $25u^5e^{-u/2}$ in the forward and reverse directions, respectively. For the two fixed exponential kernels above, the [sharp truncation theorem](paper/abel-nicolas-errors.md#7-sharp-lengths-for-the-truncated-kernels) shows that, for fixed $r\ge 0$, using length $r\log u$ gives arithmetic error $O(1/u)$ in either direction exactly when $r\ge 2$.

The [joint logarithmic law](paper/abel-nicolas-errors.md#6-the-joint-law-and-the-direction-of-a-shift) allows repeated zeros and rational relations among their ordinates. The two variances agree. The correlation at the same argument lies strictly between $3953/4000$ and one. A sufficiently small positive shift of the product observation increases the correlation.

## Verify the proof

Install Git, [elan](https://github.com/leanprover/elan) and Python 3.11 or later. Run the following commands from this directory. The [toolchain](lean/lean-toolchain) selects Lean 4.36.0 and the [manifest](lean/lake-manifest.json) pins the external packages.

```sh
cd lean
lake build
lake env python3 -B checks/verify.py --jobs 12 --replay
```

The verifier re-elaborates all 17 local modules in an empty directory, runs the [statement comparisons](lean/checks/Statements.lean) and checks 56 axiom lists. The replay starts with an empty kernel at trust level zero and checks 128,583 declarations. Compare the output with the [axiom lists](research/Axioms.txt) and `.lake/AbelNicolasModules.tsv` with the [module table](research/Modules.tsv). The [audit](research/Audit.md) relates each statement to the manuscript.

All three theorems below have the same conclusion, `MathPapers.AbelNicolas.Results`. Its 27 fields include absolute integrability on the common arithmetic domain, both recovery estimates, the joint law, the covariance series and the truncation criterion.

| Theorem in `MathPapers.AbelNicolas` | Input and logical dependencies |
|---|---|
| [`results_of_rh`](lean/AbelNicolasErrors/Results.lean) | Takes `RiemannHypothesis` as a hypothesis. Uses only `propext`, `Classical.choice` and `Quot.sound`. |
| [`FromPrimes.results`](lean/AbelNicolasErrors/FromPrimes.lean) | Supplies the proof of that hypothesis from [Hense, Theorem 1 and the prime tests](https://doi.org/10.5281/zenodo.25211110). Uses the same three axioms. |
| [`Canonical.results`](lean/AbelNicolasErrors/Canonical.lean) | Supplies the registered PaperLib theorem. This application uses one additional axiom asserting the Riemann hypothesis. |

## Reproduce the paper and figure

From the directory containing this guide, use [uv](https://docs.astral.sh/uv/) for the numerical checks and the plot. The manuscript check uses Python and Poppler.

```sh
uv run research/check_calculations.py
uv run paper/figures/generate_figures.py
python3 -B research/check_manuscript.py --pdf paper/abel-nicolas-errors.pdf
```

The numerical checks include rational bounds, 28 finite arithmetic examples and 11 tests on a finite sum with repeated frequencies. Figure 1 uses the first 100 positive zero ordinates and their negatives. The proof of the correlation bound and the sign of the derivative uses the full series and requires no numerical zero list.

The following commands build the PDF in a temporary directory. The release used Tectonic 0.17.0 with the timestamp below. Different TeX bundles can change the bytes.

```sh
out=$(mktemp -d)
(cd paper/latex && SOURCE_DATE_EPOCH=1798463548 tectonic --outdir "$out" main.tex)
cmp "$out/main.pdf" paper/abel-nicolas-errors.pdf
```

The same sources support pdfLaTeX and BibTeX. For the aiXiv source archive, run `python3 -B research/build_html_source.py "$out/abel-nicolas-errors.zip"` with a fresh output filename. The script packages the vector figure for print, the Markdown figure as an embedded PNG for LaTeXML, and the repository license.

## Authorship and license

Peter Hense is the sole author and takes responsibility for the mathematics, formal proofs and manuscript. OpenAI Codex assisted with the research, proofs, Lean code, figure and drafting.

The author's original manuscript, figures, scripts, documentation and Lean proofs are licensed under [CC BY 4.0](../../../LICENSE). External dependencies retain their own licenses.
