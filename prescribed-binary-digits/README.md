# Pairwise Coprime Composites with Prescribed Leading and Trailing Binary Digits

Peter Hense (2026). *Pairwise Coprime Composites with Prescribed Leading and Trailing Binary Digits*. Zenodo, version 1.0.0. [DOI 10.5281/zenodo.25642796](https://doi.org/10.5281/zenodo.25642796) · [All versions](https://doi.org/10.5281/zenodo.25642795)

[All papers](https://github.com/phense/math-papers) · [PDF](paper/prescribed-binary-digits.pdf) · [Read online](paper/prescribed-binary-digits.md) · [LaTeX sources](paper/latex/main.tex) · [Lean proof](lean/PrescribedBinaryDigits.lean)

For every sufficiently large prime $p$, the construction gives a squarefree composite with $p$ binary digits and two long blocks of ones at the ends. Its prime factors are one modulo $2p$ and are disjoint across indices. The blocks have length proportional to $p$ for two or three factors and of order $p/\log p$ for a growing number of factors.

## Verify the proof

With Git and [elan](https://github.com/leanprover/elan) installed, run the following command from this directory. Lake uses the compiler and dependencies pinned in the package. The default target imports the proofs, prints the theorem types and axiom lists and rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`.

```sh
(cd lean && lake build)
```

The [audit entry point](lean/PrescribedBinaryDigits.lean) checks eight statements. [ShortIntervalLinnik](lean/checks/focused/ShortIntervalLinnik.lean) proves Theorem 2 from PaperLib. [LinearBitRealization](lean/checks/focused/LinearBitRealization.lean) proves Lemma 3 and the three cases of Theorem 1. [CompositeRealization](lean/checks/focused/CompositeRealization.lean) contains the three-factor residue calculation, Proposition 4 and the finite example. The example uses explicit primes and is independent of the unspecified threshold in the general theorem.

## Build the PDF

From this directory run

```sh
cd paper/latex
tectonic main.tex
```

With TeX Live, run pdfLaTeX, BibTeX and two further passes of pdfLaTeX on `main`.

## Authorship and licenses

Peter Hense is the sole author and takes responsibility for the mathematics, formal proofs and text. AI coding agents assisted with the research, formalization and drafting. The manuscript reports the scope of the kernel checks and the axiom lists.

Peter Hense licenses his original manuscript, Lean proofs and accompanying materials under [CC BY 4.0](../LICENSE). The external Lean libraries are fetched separately under their own licenses.
