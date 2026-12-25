# Small Prime Factors of Mersenne Numbers and the Order of Two

Peter Hense (2026). *Small Prime Factors of Mersenne Numbers and the Order of Two*. Zenodo, version 1.0.0. [DOI 10.5281/zenodo.25642794](https://doi.org/10.5281/zenodo.25642794) · [All versions](https://doi.org/10.5281/zenodo.25642793)

[All papers](https://github.com/phense/math-papers) · [PDF](paper/mersenne-factors-and-orders.pdf) · [Read online](paper/mersenne-factors-and-orders.md) · [LaTeX sources](paper/latex/main.tex) · [Lean proof](lean/MersenneFactorsAndOrders.lean) · [Unconditional estimates](lean/splitting/OrderEstimates.lean)

The number of primes $p\le x$ for which $2^p-1$ has a prime divisor at most $p^{1+\epsilon}$ is $O(\epsilon\pi(x))$, uniformly for $x\ge2$ and $\epsilon\ge0$. The same sieve bounds the number of odd primes $q\le x$ for which the order of two is a prime power by $O(x/\log^2 x)$. The verification guide explains how to check the unconditional estimates in Lean 4.34.1 alongside the Lean 4.36.0 proofs.

## Verify the proof

With Git and [elan](https://github.com/leanprover/elan) installed, run the following command from this directory. Lake uses the compiler and dependencies pinned in the package. The default target imports the proofs, prints the theorem types and axiom lists and rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`.

```sh
(cd lean && lake build)
```

The [main entry point](lean/MersenneFactorsAndOrders.lean) uses Lean 4.36.0. Its first four statements take [JointDensity](lean/MersennePrimes/JointEstimate.lean) as a hypothesis. The other six statements have no such premise.

For the unconditional forms of Theorems 1 and 2, use the locked dependencies in a separate Lake directory. From here, fetch the packages using the committed manifest, apply the four compatibility patches required by these imports, and build.

```sh
(cd lean/splitting && lake env true && python3 prepare.py && lake build)
```

[prepare.py](lean/splitting/prepare.py) reads OpenAI's Lean 4.34.1 patches from the pinned OAI commit. It checks each revision, skips applied patches and refuses to patch symlinked or modified checkouts. The patches affect AINTLIB, ClassFieldTheory, PrimeNumberTheoremAnd and rellich-kondrachov. This step follows the [upstream instructions](https://github.com/cadamcat/artin-primitive-roots-lean4/tree/0006d5f8a117b80ccf1e78d56a53e11e61dcb9b3#build-and-verify) with the package paths of this checkout. Use the committed manifest to avoid regenerating it with the dependency's update hook.

The [second entry point](lean/splitting/OrderEstimates.lean) uses Lean 4.34.1 throughout, including the sieve and [the splitting proof](lean/splitting/MersennePrimes/JointMain.lean). It imports Yao Xu's [ArtinPrimitiveRoots](https://github.com/cadamcat/artin-primitive-roots-lean4/tree/0006d5f8a117b80ccf1e78d56a53e11e61dcb9b3), which depends on OpenAI's OAI library. The [manifest](lean/splitting/lake-manifest.json) pins both sources. Keep the two Lake environments separate because some local module names occur in both.

On 2026-12-25 the 4.34.1 check rebuilt all 142 local proof modules and the audit module with the pinned external dependencies already compiled. The patch step was tested twice on isolated checkouts and produced the exact Lean diffs of the compiled dependencies. This verification used cached dependencies. The external analytic library requires Lean 4.34.1, so running only the main Lean 4.36.0 build leaves the splitting hypothesis explicit.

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
