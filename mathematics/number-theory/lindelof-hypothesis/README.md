# The Lindelöf hypothesis via averaged prime sums

[All papers](../../../README.md) · [Read the PDF](paper/lindelof-hypothesis.pdf) · [Read online](paper/lindelof-hypothesis.md) · [LaTeX sources](paper/latex) · [Lean proof](lean/LindelofHypothesis/LindelofProof.lean)

For every $\varepsilon>0$ there are constants $C>0$ and $T\geq 1$ such that

$$
|\zeta(1/2+it)|\leq C t^\varepsilon \qquad(t\geq T).
$$

[OpenAI’s Theorem 1.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf) already implies this bound over the rationals. Section 3 gives a sufficient criterion using one fixed finite convex average of a prime sum. The shifts and weights may be prescribed in advance. Even if the average cancels some residues, failure of the bound forces at least one zero to the right of the critical line to contribute. We apply the criterion to two dilations.

The argument uses OpenAI's Gaussian explicit formula, rounding theorem and arithmetic and geometric comparisons. The [source and license notes](lean/vendor/openai-math/NOTICE.md) identify the imported proofs and describe the port to Lean 4.36.0. The main theorem uses neither RH nor GRH as a hypothesis.

## From the manuscript to Lean

| Manuscript | Proof |
| --- | --- |
| Lemmas 2–3 | [Zero-free windows](lean/LindelofHypothesis/HorizontalLog.lean) and [growth at nearby heights](lean/LindelofHypothesis/NearbyLindelof.lean) |
| Proposition 4 | [A zero with nonzero multiplier](lean/LindelofHypothesis/VisibleZero.lean) |
| Proposition 5 | [Averaging the residues](lean/LindelofHypothesis/AveragedPoles.lean) and [selecting intervals](lean/LindelofHypothesis/AveragedCriterion.lean) |
| Lemma 6 | [Rounding to one band](lean/vendor/openai-math/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Round/Proof.lean) |
| Proposition 7 | [Comparison over the rationals](lean/LindelofHypothesis/RationalComparison.lean) and [exclusion of a prime excess](lean/LindelofHypothesis/ArithmeticAverage.lean) |
| Theorem 1 | [The two-point average](lean/LindelofHypothesis/LindelofProof.lean) and [the explicit quantifiers](lean/checks/StandardImports.lean) |

## Verify the proof

[Zenodo archives the Lean proof, version 1.0.0](https://doi.org/10.5281/zenodo.25193490). The archive contains the [Lean sources at revision 1daf047be2b9](https://github.com/phense/published-papers/tree/1daf047be2b907523cc65b5a5b9c6e95b93487b7/01-lindelof-hypothesis/lean), the licenses and a verification guide.

With Git and [elan](https://github.com/leanprover/elan) installed, start in the paper directory (`lindelof-hypothesis`) or the extracted archive (`lindelof-lean-1.0.0`). The first build fetches the pinned dependencies and compiles the comparison proofs.

```sh
cd lean
lake build
lake env lean checks/StandardImports.lean
lake env lean checks/Audit.lean
lake env lean checks/IndependentProof.lean
```

The last check follows the proof terms from `MathPapers.LindelofHypothesis.lindelof` and replays the dependencies in an empty Lean kernel environment. The axiom report for the main theorem is

```text
'MathPapers.LindelofHypothesis.lindelof' depends on axioms: [propext, Classical.choice, Quot.sound]
```

For a kernel replay of the entire package, run `lake env lean checks/PackageProofs.lean` in the same directory. With `leanexport` and `nanoda_bin` in the Lean toolchain's `bin` directory, `lake env bash checks/nanoda.sh` checks the exported proof independently.

## Build the PDF

From the paper directory, run

```sh
cd paper/latex
tectonic main.tex
```

The directory includes the style file and bibliography. With TeX Live, run pdfLaTeX, BibTeX and two further passes of pdfLaTeX on `main`.

## Authorship and licenses

Peter Hense takes responsibility for the manuscript and formalization. Under his direction, AI coding agents including OpenAI Codex developed proof arguments, wrote Lean code and drafted the manuscript. The paper includes the verification details and disclosure.

Peter Hense licenses his original manuscript, Lean proofs and accompanying materials under [CC BY 4.0](../../../LICENSE). The [OpenAI sources](lean/vendor/openai-math) retain their [Apache 2.0 license](lean/vendor/openai-math/LICENSE).
