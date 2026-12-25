# Prime powers and the oscillatory structure of the Abel remainder

Peter Hense (2026). *Prime powers and the oscillatory structure of the Abel remainder*. Zenodo, version 1.0.0. [DOI 10.5281/zenodo.25241774](https://doi.org/10.5281/zenodo.25241774) · [All versions](https://doi.org/10.5281/zenodo.25241773)

[All papers](https://github.com/phense/math-papers) · [Read the PDF](paper/signed-abel-remainder.pdf) · [Read online](paper/signed-abel-remainder.md) · [LaTeX sources](paper/latex) · [Lean proof](lean/SignedAbelRemainder.lean)

At each prime the jumps of $\pi(x)$ and $\theta(x)/\log x$ cancel. The resulting Abel remainder is continuous. With $\mathrm{Li}(x)$ integrated from 2, it satisfies

$$
D(x)=\pi(x)-\mathrm{Li}(x)-\frac{\theta(x)-x}{\log x}
=\frac{2}{\log 2}+\int_2^x\frac{\theta(t)-t}{t\log^2 t}dt.
$$

Under the Riemann hypothesis, the zeros in the prime-square correction contribute at the fourth root even though $\mu(4)=0$. Write $u=\log x$. A zero of ordinate $\gamma$ contributes the phase $e^{i\gamma u/2}$ at the fourth root and its square at the square root. Theorem 1 shows that these two centered remainders have a strictly positive mixed third moment and cannot approach their marginal minima together.

Theorems 2, 4 and 5 give the expansion through any fixed order, the joint logarithmic law for finite families and the exact covariance criterion. Each coordinate may use its own weight $dt/(t\log^r t)$ with $r>0$. The limiting law retains all resonances among the scaled ordinates. No independence assumption on the ordinates is needed.

## From the manuscript to Lean

| Manuscript result | Proof modules |
| --- | --- |
| Theorem 1. Fourth-root term and dependence | [FourthRoot](lean/SignedAbelRemainder/FourthRoot.lean), [Law](lean/SignedAbelRemainder/Law.lean), [Dependence](lean/SignedAbelRemainder/Dependence.lean), [Geometry](lean/SignedAbelRemainder/Geometry.lean) |
| Theorem 2. Prime powers and normalized profiles | [Inversion](lean/SignedAbelRemainder/Inversion.lean), [Expansion](lean/SignedAbelRemainder/Expansion.lean), [Profiles](lean/SignedAbelRemainder/Profiles.lean), [Classification](lean/SignedAbelRemainder/Classification.lean) |
| Lemma 3. Weighted explicit formula and the threshold at $r=1$ | [Primitive](lean/SignedAbelRemainder/Primitive.lean), [ZeroIntegral](lean/SignedAbelRemainder/ZeroIntegral.lean), [Drift](lean/SignedAbelRemainder/Drift.lean), [WeightCases](lean/SignedAbelRemainder/WeightCases.lean) |
| Theorem 4. Joint law and simultaneous limits | [Resonance](lean/SignedAbelRemainder/Resonance.lean), [Joint](lean/SignedAbelRemainder/Joint.lean), [Support](lean/SignedAbelRemainder/Support.lean), [Extrema](lean/SignedAbelRemainder/Extrema.lean) |
| Theorem 5. Multiplicity, covariance and rank | [Multiplicity](lean/SignedAbelRemainder/Multiplicity.lean), [Covariance](lean/SignedAbelRemainder/Covariance.lean), [Rank](lean/SignedAbelRemainder/Rank.lean) |
| Proposition 7. Obstruction to finite logarithmic subtraction | [LogPolynomial](lean/SignedAbelRemainder/LogPolynomial.lean), [LowerLayers](lean/SignedAbelRemainder/LowerLayers.lean), [LogCut](lean/SignedAbelRemainder/LogCut.lean) |
| Corollary 8. Application of the arithmetic prime test | [FromPrimes](lean/SignedAbelRemainder/FromPrimes.lean) |

[Core](lean/SignedAbelRemainder/Core.lean) keeps RH explicit wherever it is needed. [FromPrimes](lean/SignedAbelRemainder/FromPrimes.lean) supplies the proof from [Paper 02](https://doi.org/10.5281/zenodo.25211110) in five separate applications. The Lean proof of Lemma 3 establishes convergence of the corrected error. The exponential rate in (11), the general product formula (20) and the additional conclusions under independence hypotheses in Corollary 6 have analytic proofs in the manuscript.

## Verify the proof

Start in `02b-signed-abel-remainder` with Git and [elan](https://github.com/leanprover/elan) installed. The [toolchain](lean/lean-toolchain) selects Lean 4.36.0. The [manifest](lean/lake-manifest.json) pins Paper 02 at [revision 36276967fa29](https://github.com/phense/math-papers/tree/36276967fa29b4339d96ed1c6cc76cd13a48bd5f/02-von-koch-prime-error/lean) and includes the dependencies of [Paper 01](https://doi.org/10.5281/zenodo.25193490).

```sh
cd lean
lake build
lake env lean checks/StandardImports.lean
lake env lean checks/Paper02.lean
```

For the full audit, run `bash checks/verify.sh` from the same `lean` directory. The [script](lean/checks/verify.sh) also needs Python 3 and the executables `leanexport` and `nanoda_bin` in the Lean toolchain's `bin` directory. The [export check](lean/checks/nanoda.py) uses the lean4export 3.1.0 format.

The [47 selected results](lean/checks/Results.txt) reach all 369 explicit declarations across the 41 modules. Their axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. [Kernel replay](lean/checks/Replay.lean) from an empty environment and independent checking with Nanoda covered the same 122,617 names, including generated recursors. The [reconciliation script](lean/checks/reconcile.py) compares the inventories and checks the separation of the analytic and arithmetic proofs.

## Build the PDF

From the paper directory run

```sh
cd paper/latex
tectonic main.tex
```

With TeX Live, run pdfLaTeX, BibTeX and two further passes of pdfLaTeX on `main`.

## Authorship and licenses

Peter Hense is the sole author and takes responsibility for the mathematics, formal proofs and text. OpenAI Codex assisted with the mathematical arguments, Lean implementation and drafting. Section 7 reports the formal verification.

Peter Hense licenses his original manuscript, Lean proofs and accompanying materials under [CC BY 4.0](../LICENSE). The [source notice](https://github.com/phense/math-papers/blob/30e956de5b79f0dc84ad4dcfb60275b1e37c311b/01-lindelof-hypothesis/lean/vendor/openai-math/NOTICE.md) describes the OpenAI proofs used by Paper 01. Those sources retain their [Apache 2.0 license](https://github.com/phense/math-papers/blob/30e956de5b79f0dc84ad4dcfb60275b1e37c311b/01-lindelof-hypothesis/lean/vendor/openai-math/LICENSE).
