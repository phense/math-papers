# Distinct Prime Divisors of Normalized Cyclotomic Values at Two

Peter Hense (2026). *Distinct Prime Divisors of Normalized Cyclotomic Values at Two*. Zenodo, version 1.0.0. [DOI 10.5281/zenodo.25642792](https://doi.org/10.5281/zenodo.25642792) · [All versions](https://doi.org/10.5281/zenodo.25642791)

[All papers](https://github.com/phense/math-papers) · [PDF](paper/cyclotomic-prime-divisors.pdf) · [Read online](paper/cyclotomic-prime-divisors.md) · [LaTeX sources](paper/latex/main.tex) · [Lean proof](lean/CyclotomicPrimeDivisors.lean)

For each of two classes of indices $m<X$, more than $X^{61/100}$ distinct normalized cyclotomic values at two have the required number of distinct prime divisors. The threshold is two divisors for $m\not\equiv4\pmod8$ and three for $m\equiv4\pmod8$. A second count restricts the odd part of the index to at most two prime factors.

## Verify the proof

With Git and [elan](https://github.com/leanprover/elan) installed, run the following command from this directory. Lake uses the compiler and dependencies pinned in the package. The default target imports the proofs, prints the theorem types and axiom lists and rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`.

```sh
(cd lean && lake build)
```

Open [CyclotomicPrimeDivisors.lean](lean/CyclotomicPrimeDivisors.lean) for the complete audit list. Theorem 1 is in [CyclotomicUpgrade61](lean/checks/focused/CyclotomicUpgrade61.lean). Theorem 2 and the first two alternatives are in [ChenArtinDichotomy5001](lean/checks/focused/ChenArtinDichotomy5001.lean). The [two-base argument](lean/checks/focused/Rank2SubgroupArtinDichotomy5001.lean) uses the same restricted set.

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
