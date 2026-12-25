# The prime number theorem via averaged prime sums

[All papers](../README.md) · [Read the PDF](paper/von-koch-prime-error.pdf) · [Read online](paper/von-koch-prime-error.md) · [LaTeX sources](paper/latex) · [Lean proof](lean/VonKochPrimeError.lean)

How much information about the primes suffices to recover the error in the prime number theorem? Fix real numbers $q>1$ and $a>0$. For $x>0$ put

$$
S_q(x)=\sum_{p\le x}\frac{(p-1)\log p}{p^2}
\left((1-p/x)^2-\max(0,1-qp/x)^2\right).
$$

Theorem 1 proves that the following two statements are equivalent.

- $S_q(n^a)\le\log q$ for every sufficiently large positive integer $n$.
- $\pi(x)-\mathrm{Li}(x)=O(\sqrt{x}\log x)$ as $x\to\infty$, where $\mathrm{Li}(x)=\int_2^x du/\log u$.

The proof of this equivalence works before invoking the arithmetic comparison. Applying the comparison gives the strict inequality $S_q(x)<\log q$ for every real $x>0$. For $x\ge q$ the deficit is at least $2(\sqrt q-1)/(5\sqrt x)$.

Theorem 2 uses the values at three consecutive squares to recover pointwise error rates, allowing an error of at most $M/n^3$ at $n^2$ for a fixed $M\ge0$. Theorems 10 and 11 give the sharp perturbation threshold for the sign and recover the multiplicity of a zero at a prescribed ordinate. [Section 10](paper/von-koch-prime-error.md#10-the-remaining-pointwise-question) explains which stronger uniform estimate remains open.

## From the manuscript to Lean

| Manuscript | Proof |
| --- | --- |
| Theorems 1 and 5 | [Finite prime sums](lean/VonKochPrimeError/SingleFinite.lean) and [the von Koch equivalence](lean/VonKochPrimeError/SingleCriterion.lean) |
| Theorem 2 and Lemma 6 | [Precision at consecutive squares](lean/VonKochPrimeError/SquarePrecision.lean) and [pointwise rates](lean/VonKochPrimeError/SquareCriteria.lean) |
| Theorem 7 | [Detection of a zero](lean/VonKochPrimeError/Detection.lean) and [recovery from the prime error](lean/VonKochPrimeError/Recovery.lean) |
| Proposition 8 and completion of Theorem 1 | [Paper 01 comparison](../01-lindelof-hypothesis/lean/LindelofHypothesis/ArithmeticAverage.lean), [two dilations](lean/VonKochPrimeError/PrimeTests.lean) and [strict sign](lean/VonKochPrimeError/FromPrimes.lean) |
| Lemma 9 and Theorems 10–11 | [Prime cubes](lean/VonKochPrimeError/GapExpansion.lean), [sign threshold](lean/VonKochPrimeError/GapThreshold.lean) and [multiplicity](lean/VonKochPrimeError/MeasuredOrder.lean) |
| Theorem 12 | [Adaptive Hann estimate](lean/VonKochPrimeError/Adaptive.lean) and [explicit bounds](lean/VonKochPrimeError/Unconditional.lean) |
| Theorems 13–14 | [Large values](lean/VonKochPrimeError/LargeValues.lean), [moments](lean/VonKochPrimeError/Moments.lean) and [every dilation](lean/VonKochPrimeError/Endpoint.lean) |

[OpenAI's preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf) already gives the required zero location in Theorem 1.1 over the rationals. Section 6 of this paper uses the arithmetic and geometric comparisons of OpenAI's Theorems 5.5 and 5.6 via [Paper 01, Proposition 7](../01-lindelof-hypothesis/paper/lindelof-hypothesis.md#5-the-arithmetic-comparison). The [dependency check](lean/checks/PackageProofs.lean) traces both comparisons and the rounding theorem in the proof of RH. It excludes the final upstream zero-location results, the Lindelöf conclusion and the PaperLib RH axiom.

## Verify the proof

Start in `02-von-koch-prime-error` with Git and [elan](https://github.com/leanprover/elan) installed. Lake fetches [Paper 01 at revision 30e956d](https://github.com/phense/math-papers/tree/30e956de5b79f0dc84ad4dcfb60275b1e37c311b/01-lindelof-hypothesis/lean) and the other [pinned dependencies](lean/lake-manifest.json). The toolchain is Lean 4.36.0.

```sh
cd lean
lake build
lake env lean checks/StandardImports.lean
lake env lean checks/Statements.lean
lake env lean checks/Single.lean
lake env lean checks/Squares.lean
lake env lean checks/Audit.lean
```

The [statement checks](lean/checks/Statements.lean) expand the quantifiers for RH, the prime bounds and the finite samples. The [audit](lean/checks/Audit.lean) prints 716 declarations and their axiom dependencies. Two examples are

```text
'MathPapers.VonKochPrimeError.Single.primeSum_iff_von_koch' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.VonKochPrimeError.rh_from_prime_sums' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The standalone [PaperLib comparison](lean/checks/PaperLibCorollaries.lean) illustrates an alternative proof with an extra RH axiom. It lies outside the package imports.

Run `lake env lean checks/PackageProofs.lean` in `lean/` to replay all 73 modules and their dependencies in an empty Lean kernel. For an independent check of selected proofs, use `bash checks/nanoda.sh` with Python 3, `leanexport` and `nanoda_bin` installed. To reproduce the full export reported in Section 11, run the following in Bash from `lean/` with the two binaries in the toolchain's `bin` directory.

```bash
set -eo pipefail
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
bin="$(lean --print-prefix)/bin"
lean --run checks/ExportRoots.lean > .lake/package.names
python3 -c 'import os, sys
names = open(".lake/package.names").read().splitlines()
assert names and len(names) == len(set(names))
os.execv(sys.argv[1], [sys.argv[1], "VonKochPrimeError", "--", *names])' \
  "$bin/leanexport" | "$bin/nanoda_bin" checks/Nanoda.json
```

## Build the PDF

From `02-von-koch-prime-error` run

```sh
cd paper/latex
tectonic main.tex
```

The style file and bibliography are included. With TeX Live, run pdfLaTeX, BibTeX and two further passes of pdfLaTeX on `main`.

## Authorship and licenses

Peter Hense is the sole author and takes responsibility for the manuscript and formalization. AI coding agents including OpenAI Codex assisted with the arguments, Lean proofs and drafting. Section 11 records the verification and disclosure.

Peter Hense licenses his original manuscript, Lean proofs and accompanying materials under [CC BY 4.0](../LICENSE). The [source notice](../01-lindelof-hypothesis/lean/vendor/openai-math/NOTICE.md) describes the port of the OpenAI proofs used by Paper 01. Those sources retain their [Apache 2.0 license](../01-lindelof-hypothesis/lean/vendor/openai-math/LICENSE).
