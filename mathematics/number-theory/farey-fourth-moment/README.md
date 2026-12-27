# The Fourth Moment of Farey Discrepancy

Peter Hense (2026). *The Fourth Moment of Farey Discrepancy*. Zenodo preprint, version 1.0.0. [DOI 10.5281/zenodo.25694387](https://doi.org/10.5281/zenodo.25694387) · [All versions](https://doi.org/10.5281/zenodo.25694386) · [aiXiv 2612.11474](https://aixiv.online/abs/2612.11474)

[PDF](paper/farey-fourth-moment.pdf) · [Read online](paper/farey-fourth-moment.md) · [LaTeX sources](paper/latex/main.tex) · [Lean package](lean/FareyFourthMoment.lean) · [All papers](https://github.com/phense/published-papers)

## Where the mass goes

Count the positive Farey fractions of order $N$ up to $x$ and subtract $x$ times their total number. Call this difference $D_N(x)$. Under the Riemann hypothesis, the measures $N^{-3}D_N(x)^4 dx$ converge weakly on the circle. Every reduced fraction of denominator $q$ receives mass $2I/q^5$, where

$$
I=\int_0^\infty F(t)^4 dt,
\qquad F(t)=\sum_{1\le m\le t}\varphi(m)\left(\frac1m-\frac1t\right)-\frac{3t}{\pi^2}.
$$

Zero and one represent a single point on the circle. On the interval each endpoint receives mass $I$. The total limit is $2I\zeta(4)/\zeta(5)$. Omitting all denominators above any fixed cutoff loses a positive amount of mass.

For each $0<p<1/2$ the error against the atomic limit is $O_p(N^{-p})$ uniformly over the bounded Lipschitz unit ball. A second approximation keeps the widths of the peaks. It achieves the same rate in total variation against a density that changes with $N$.

The proof uses the counting convention and second moment of [Hense, §3 and Theorems 3.1 and 3.3](https://doi.org/10.5281/zenodo.25693988). [Section 2.4](paper/farey-fourth-moment.md#24-the-second-moment) gives the calculation, and the [Lean proof](lean/FareyFourthMoment/SecondMoment.lean) is included in this package.

## Verify the proof

Install Git, [elan](https://github.com/leanprover/elan) and Python 3.11 or later. Run the following commands from this directory. The [toolchain](lean/lean-toolchain) selects Lean 4.36.0 and the [manifest](lean/lake-manifest.json) pins the external packages.

```sh
cd lean
lake build
lake env python3 -B checks/verify.py --jobs 12 --replay
```

The verifier re-elaborates all 87 local modules into an empty directory, runs the [statement comparisons](lean/checks/Statements.lean), checks the 249 axiom lists and replays 66,057 declarations in an empty kernel. Compare the output with the [axiom lists](research/Axioms.txt) and `.lake/FareyModules.tsv` with the [dependency table](research/FareyModules.tsv). The [verification record](research/Audit.md) describes the statements and assumptions.

| Question | Lean checks |
|---|---|
| How much mass lies outside the rational intervals? | [Complement](lean/checks/Minor.lean) and [profile error](lean/checks/Profile.lean) |
| What are the interval and circle limits? | [Spatial limits](lean/checks/Spatial.lean) and [individual peaks](lean/checks/Relative.lean) |
| Which weaker assumption suffices, and what does a sharp upper bound imply? | [Dyadic condition](lean/checks/Threshold.lean) and [converse](lean/checks/Converse.lean) |
| How fast do bounded Lipschitz tests converge? | [Paired estimate](lean/checks/Pairing.lean) |
| How closely do the rescaled profiles approximate the density? | [Finite coefficient sums and total variation](lean/checks/Prefix.lean) |

Import `FareyFourthMoment.Core` for the results with explicit hypotheses. The 213 theorems in this group use only the standard axioms of Lean. The root also imports [36 corollaries](lean/FareyFourthMoment/Canonical.lean) that use an additional PaperLib axiom asserting the Riemann hypothesis.

## Reproduce the calculations and PDF

From this directory, use [uv](https://docs.astral.sh/uv/) for the numerical checks and figures. The last command requires Poppler.

```sh
uv run computations/verify_moments.py
uv run paper/figures/generate_figures.py
python3 -B research/check_manuscript.py --pdf paper/farey-fourth-moment.pdf
```

The [256-bit interval calculations](computations/intervals.txt) cover six orders through $8192$, a cosine test and the finite profile integral through $10000$. They give the lower bound $2I\zeta(4)/\zeta(5)>0.00586500106234037$ when $I$ is finite. They give no numerical upper bound on the remaining integral. The figures illustrate finite examples.

The LaTeX sources include both vector figures. With TeX Live, run `python3 -B research/build_pdf.py` to build the PDF or add `--check` for a byte comparison. The release used TeX Live 2026 with pdfTeX 1.40.29 and BibTeX 0.99e. Different TeX packages can change the bytes. With Tectonic and Poppler, `python3 -B research/build_pdf.py --check-tectonic` checks a temporary rendering.

## Authorship and license

Peter Hense is the sole author and takes responsibility for the mathematics, formal proofs and manuscript. AI coding agents assisted with the proofs, verification scripts, numerical checks, figures and drafting.

The author's original manuscript, figures, scripts, documentation and Lean proofs are licensed under [CC BY 4.0](../../../LICENSE). External dependencies retain their own licenses.
