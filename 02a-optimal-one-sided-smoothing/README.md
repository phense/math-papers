# Optimal one-sided smoothing in the prime number theorem

Peter Hense (2026). *Optimal one-sided smoothing in the prime number theorem*. Zenodo, version 1.0.0. [DOI 10.5281/zenodo.25232919](https://doi.org/10.5281/zenodo.25232919) · [All versions](https://doi.org/10.5281/zenodo.25232918)

[All papers](https://github.com/phense/math-papers) · [Read the PDF](paper/optimal-one-sided-smoothing.pdf) · [Read online](paper/optimal-one-sided-smoothing.md) · [LaTeX sources](paper/latex) · [Lean proof](lean/OneSidedSmoothing.lean)

A one-sided average reduces the contributions of the zeta zeros in the explicit formula at the price of moving the main term. How should the averaging law depend on $x$?

Theorem 1 solves the first optimization problem over all probability measures on the nonnegative half-line with prescribed mean $a>0$. For the characteristic function $\phi_\mu(t)=\int e^{itx}d\mu(x)$, the minimum is

$$
\min_\mu \int_0^\infty \frac{|\phi_\mu(t)|-\mathbf1_{(0,1]}(t)}{t}dt
=J_0-\log a,\qquad 0.6123905<J_0<0.6123935.
$$

The minimizing law is unique. Its density decreases from $2/(\pi a)$ to zero on a finite interval. The formula on this interval extends to an entire function of exponential type. Section 6 expresses $J_0$ as an absolutely convergent series of rationals. Section 7 proves the displayed bounds by two finite certificates.

Theorem 2 determines the minimum cost of the displacement and the absolute contributions of the zeros through order $1/\log x$. At this order a change of shape saves $4c/\log x$ with $c>0$ beyond the saving from the optimal width. Corollary 3 gives upper bounds for the errors in $\psi$, $\theta$ and $\pi$. The matching lower bound concerns the smoothing cost.

## From the manuscript to Lean

The links below point to the main proof steps. The [root](lean/OneSidedSmoothing.lean) combines the conclusions. Follow each module's imports to inspect intermediate lemmas. The proof of the stability exponent by a smooth example, the comparison of the two definitions of the spectral constant and the alternative centering after (9) are analytic deductions in the manuscript. The Lean statements use the integral (27) and the displayed centering in (9).

| Section and argument | Lean modules |
| --- | --- |
| 1. Domain and the closed statement | [Cost](lean/OneSidedSmoothing/Cost.lean), [Solution](lean/OneSidedSmoothing/Solution.lean), [Extremum](lean/OneSidedSmoothing/Extremum.lean) |
| 2. Square root and reflected correction | [RootGeometry](lean/OneSidedSmoothing/RootGeometry.lean), [RootCredit](lean/OneSidedSmoothing/RootCredit.lean), [CausalResidue](lean/OneSidedSmoothing/CausalResidue.lean), [RootPrice](lean/OneSidedSmoothing/RootPrice.lean) |
| 3. Auxiliary minimum and the supporting inequality | [Auxiliary](lean/OneSidedSmoothing/Auxiliary.lean), [Contact](lean/OneSidedSmoothing/Contact.lean), [Dual](lean/OneSidedSmoothing/Dual.lean), [Height](lean/OneSidedSmoothing/Height.lean) |
| 4. Equality and stability | [Stability](lean/OneSidedSmoothing/Stability.lean), [Kolmogorov](lean/OneSidedSmoothing/Kolmogorov.lean) |
| 5. Traces and analytic continuation | [Shape](lean/OneSidedSmoothing/Shape.lean), [WindowDecay](lean/OneSidedSmoothing/WindowDecay.lean), [PhaseRecursion](lean/OneSidedSmoothing/PhaseRecursion.lean), [TowerExtension](lean/OneSidedSmoothing/TowerExtension.lean), [EntireDensity](lean/OneSidedSmoothing/EntireDensity.lean) |
| 6. Rounding and the rational series | [Aliases](lean/OneSidedSmoothing/Aliases.lean), [GridValue](lean/OneSidedSmoothing/GridValue.lean), [FiniteBounds](lean/OneSidedSmoothing/FiniteBounds.lean), [RationalSeries](lean/OneSidedSmoothing/RationalSeries.lean), [RationalOptimizer](lean/OneSidedSmoothing/RationalOptimizer.lean) |
| 7. Integer certificates | [DualData](lean/OneSidedSmoothing/DualData.lean), [VerifiedLower](lean/OneSidedSmoothing/VerifiedLower.lean), [PrimalData](lean/OneSidedSmoothing/PrimalData.lean), [CertifiedInterval](lean/OneSidedSmoothing/CertifiedInterval.lean) |
| 8. Ordered zeros and spectral comparison | [Ordinate](lean/OneSidedSmoothing/Ordinate.lean), [Unfolding](lean/OneSidedSmoothing/Unfolding.lean), [ZeroSum](lean/OneSidedSmoothing/ZeroSum.lean), [Expansion](lean/OneSidedSmoothing/Expansion.lean), [Budget](lean/OneSidedSmoothing/Budget.lean) |
| 9. Space of variations and strict positivity | [LaplaceSquare](lean/OneSidedSmoothing/LaplaceSquare.lean), [ResponseCoercive](lean/OneSidedSmoothing/ResponseCoercive.lean), [ResponsePositive](lean/OneSidedSmoothing/ResponsePositive.lean), [ResponseEquation](lean/OneSidedSmoothing/ResponseEquation.lean) |
| 10. Limit over moving laws | [LogGain](lean/OneSidedSmoothing/LogGain.lean), [ResponseLower](lean/OneSidedSmoothing/ResponseLower.lean), [ResponseUpper](lean/OneSidedSmoothing/ResponseUpper.lean), [ResponseAttainment](lean/OneSidedSmoothing/ResponseAttainment.lean), [ResponseGain](lean/OneSidedSmoothing/ResponseGain.lean) |
| 11. Width and bias | [WidthPrecision](lean/OneSidedSmoothing/WidthPrecision.lean), [Tilt](lean/OneSidedSmoothing/Tilt.lean), [Mellin](lean/OneSidedSmoothing/Mellin.lean), [SecondPrime](lean/OneSidedSmoothing/SecondPrime.lean), [SecondInfimum](lean/OneSidedSmoothing/SecondInfimum.lean) |
| 12. Transfer to prime errors | [SecantAverage](lean/OneSidedSmoothing/SecantAverage.lean), [PsiSecant](lean/OneSidedSmoothing/PsiSecant.lean), [SecondPsi](lean/OneSidedSmoothing/SecondPsi.lean), [FromPaper02](lean/OneSidedSmoothing/FromPaper02.lean) |
| 13. Conditional and composed imports | [Core](lean/OneSidedSmoothing/Core.lean), [FromPaper02](lean/OneSidedSmoothing/FromPaper02.lean) |

## Verify the proof

Start in `02a-optimal-one-sided-smoothing` with Git, [elan](https://github.com/leanprover/elan), Bash and Python 3 installed. The [toolchain](lean/lean-toolchain) selects Lean 4.36.0. Lake fetches [Paper 02](https://doi.org/10.5281/zenodo.25211110) at [revision 36276967fa29](https://github.com/phense/math-papers/tree/36276967fa29b4339d96ed1c6cc76cd13a48bd5f/02-von-koch-prime-error/lean) and its dependencies, including the [Lean proof of Paper 01](https://doi.org/10.5281/zenodo.25193490). The [manifest](lean/lake-manifest.json) records the exact revisions.

```sh
cd lean
lake build
lake env lean checks/Paper02.lean
python3 checks/certificates.py
bash checks/verify.sh
```

[Core](lean/OneSidedSmoothing/Core.lean) proves the optimization results and keeps the zero-location hypothesis explicit in the arithmetic estimates. [FromPaper02](lean/OneSidedSmoothing/FromPaper02.lean) imports the prime test and the estimates for prime powers and the signed transfer. The [main theorem](lean/OneSidedSmoothing.lean) combines the results. Its axiom report is

```text
'MathPapers.OneSidedSmoothing.optimal_smoothing' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The [verification script](lean/checks/verify.sh) runs the import and signature checks. [Replay](lean/checks/Replay.lean) traces the main theorem and 28 other manuscript results. All 1,819 public declarations and 26 private helpers occur in their proofs. Including generated declarations, the package has 3,082 logical roots in 245 modules. Replay checked 126,757 declarations in an empty Lean kernel. Nanoda independently checked 128,288 declarations in the full export. The [PaperLib comparison](lean/checks/Pillar.lean) uses an extra RH axiom and is excluded from the main import and export.

[The certificate check](lean/checks/certificates.py) independently evaluates the two integer certificates with exact rational arithmetic. The Lean proofs use their own checked computations.

## Build the PDF

From the paper directory run

```sh
cd paper/latex
tectonic main.tex
```

With TeX Live, run pdfLaTeX, BibTeX and two further passes of pdfLaTeX on `main`.

## Authorship and licenses

Peter Hense is the sole author and takes responsibility for the mathematics, formal proofs and text. OpenAI Codex assisted with the arguments, Lean implementation, numerical checks and drafting. Section 13 describes the formal verification.

Peter Hense licenses his original manuscript, Lean proofs and accompanying materials under [CC BY 4.0](../LICENSE). The [source notice](https://github.com/phense/math-papers/blob/30e956de5b79f0dc84ad4dcfb60275b1e37c311b/01-lindelof-hypothesis/lean/vendor/openai-math/NOTICE.md) describes the OpenAI proofs used by Paper 01. Those sources retain their [Apache 2.0 license](https://github.com/phense/math-papers/blob/30e956de5b79f0dc84ad4dcfb60275b1e37c311b/01-lindelof-hypothesis/lean/vendor/openai-math/LICENSE).
