# Polynomial Interpolation for Divisor Class Addition on Hyperelliptic Curves

**Contact Conditions and Counting Formulas in Genus Two**

Peter Hense, 2026-12-26. Follow-up to the archived 2010 bachelor's thesis.

English preprint · [Version 1.0.0](https://doi.org/10.5281/zenodo.25657360) · [All versions](https://doi.org/10.5281/zenodo.25657359) · [aiXiv](https://aixiv.online/abs/2612.11041)

[All papers](../../../README.md) · [Lean proofs](lean/GeometricJacobians.lean) · [Python implementation](python/jacobian.py) · [CC BY 4.0](../../../LICENSE)

| Edition | Manuscript | LaTeX entry point |
|---|---|---|
| Deutsch | [Polynominterpolation zur Addition von Divisorklassen auf hyperelliptischen Kurven](paper/geometric-jacobians-de.pdf) | [main-de.tex](paper/latex/main-de.tex) |
| English | [Polynomial Interpolation for Divisor Class Addition on Hyperelliptic Curves](paper/geometric-jacobians.pdf) | [main.tex](paper/latex/main.tex) |

The paper develops geometric addition for squarefree monic odd-degree models in odd characteristic, including cancellation, repeated contact and nonsplit support. Its genus-two counts relate marked quartic factors to ordered sums. No priority or patent claim is made. The original thesis and third-party texts are not redistributed.

## Try a licence

From this directory with Python 3.11+ and uv, run either command.

```sh
uv run python/licence.py --lab-enter
uv run python/licence.py --enter
```

For the first prompt paste the value after `Lab only`. For the second paste the value after `Offline ticket`. Each demo uses fresh keys and simulated day 21000. The expected serial is 123456. The small Jacobian demo has no practical security. Only the separate Ed25519 path uses a maintained signature library. A product needs its own trusted key distribution, protected signing service, clock and policy. The demonstration does not persist issuer keys.

A separate process can check the Ed25519 ticket with `uv run python/licence.py --public-hex PUBLIC_HEX --product 42 --day 21000` and the public key from the issuing run. Do not accept trust keys from customers.

## Reproduce the checks

```sh
python3 -B python/verify.py
uv run python/test_licence.py
cd lean
lake build GeometricJacobians
lake env lean checks/Audit.lean
```

[Verification](research/Review.md) specifies which results are formal. The [tables](research/Tables.txt) and [kernel audit](research/Axioms.txt) record the runs. Chapter 10 describes the Lean hypotheses. Python uses ascending coefficient tuples. The empty tuple means the zero polynomial. The curve constructor rejects a leading coefficient that vanishes modulo the field characteristic. Calling `bezout((), ())` raises `ValueError`. The licence encoder requires integer fields within their encoded ranges and rejects booleans.

## Rebuild

Run `./paper/build.sh` with Python 3 and Tectonic to build both PDFs. Edit `body.tex` and `abstract.tex` for English, and `body-de.tex` and `abstract-de.tex` for German. BibTeX reads the shared [references.bib](paper/latex/references.bib) and numbers the entries in citation order.

After changing a Python listing, the Lean source or the audit output, run `python3 paper/listings.py` to refresh [appendices.tex](paper/latex/appendices.tex). The [generator](paper/listings.py) preserves Python indentation and transliterates Lean symbols for print. The build runs `python3 paper/listings.py --check` and stops if the listings are stale. Run `uv run paper/figures/generate_figures.py` to regenerate the vector and raster figures with their localized legends. The finite-field plot has no language-specific labels.

To test pdfLaTeX independently, run the following in a temporary copy of `paper/latex`. Replace `main` with `main-de` for German.

```sh
pdflatex -halt-on-error main.tex
bibtex main
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

Original work © 2026 Peter Hense, CC BY 4.0. See the [repository license](../../../LICENSE).
