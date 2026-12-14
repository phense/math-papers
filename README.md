# Math Papers

Mathematical preprints and their Lean 4 proofs by Peter Hense.

## 01 · The Lindelöf hypothesis via averaged prime sums

[Read the PDF](01-lindelof-hypothesis/paper/lindelof-hypothesis.pdf) · [Read online](01-lindelof-hypothesis/paper/lindelof-hypothesis.md) · [LaTeX sources](01-lindelof-hypothesis/paper/latex) · [Lean proof](01-lindelof-hypothesis/lean/LindelofHypothesis/LindelofProof.lean)

For every $\varepsilon>0$ there are constants $C>0$ and $T\geq 1$ such that

$$
|\zeta(1/2+it)|\leq C t^\varepsilon \qquad(t\geq T).
$$

The proof tests a weighted sum over primes at two dilations. If the bound fails, some zero to the right of the critical line contributes to this average. Its contribution forces an excess of primes that contradicts two comparison theorems of OpenAI over the rationals.

The argument uses OpenAI's Gaussian explicit formula, rounding theorem and arithmetic and geometric comparisons. The [source and license notes](01-lindelof-hypothesis/lean/vendor/openai-math/NOTICE.md) identify the imported proofs and describe the port to Lean 4.36.0. The main theorem uses neither RH nor GRH as a hypothesis.

### From the manuscript to Lean

| Manuscript | Proof |
| --- | --- |
| Lemmas 2–3 | [Zero-free windows](01-lindelof-hypothesis/lean/LindelofHypothesis/HorizontalLog.lean) and [growth at nearby heights](01-lindelof-hypothesis/lean/LindelofHypothesis/NearbyLindelof.lean) |
| Proposition 4 | [A zero with nonzero multiplier](01-lindelof-hypothesis/lean/LindelofHypothesis/VisibleZero.lean) |
| Proposition 5 | [Averaging the residues](01-lindelof-hypothesis/lean/LindelofHypothesis/AveragedPoles.lean) and [selecting intervals](01-lindelof-hypothesis/lean/LindelofHypothesis/AveragedCriterion.lean) |
| Lemma 6 | [Rounding to one band](01-lindelof-hypothesis/lean/vendor/openai-math/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Round/Proof.lean) |
| Proposition 7 | [Comparison over the rationals](01-lindelof-hypothesis/lean/LindelofHypothesis/RationalComparison.lean) and [exclusion of a prime excess](01-lindelof-hypothesis/lean/LindelofHypothesis/ArithmeticAverage.lean) |
| Theorem 1 | [The two-point average](01-lindelof-hypothesis/lean/LindelofHypothesis/LindelofProof.lean) and [the explicit quantifiers](01-lindelof-hypothesis/lean/checks/StandardImports.lean) |

### Verify the proof

With Git and [elan](https://github.com/leanprover/elan) installed, run the following from the repository root. The first build fetches the pinned dependencies and compiles the comparison proofs.

```sh
cd 01-lindelof-hypothesis/lean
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

### Build the PDF

From the repository root, run

```sh
cd 01-lindelof-hypothesis/paper/latex
tectonic main.tex
```

The directory includes the style file and bibliography. With TeX Live, run pdfLaTeX, BibTeX and two further passes of pdfLaTeX on `main`.

## Authorship and licenses

Peter Hense takes responsibility for the manuscript and formalization. AI coding agents assisted with the proofs, Lean code and drafting. The paper includes the verification details and disclosure.

The author's work is available under the [MIT License](LICENSE). The [OpenAI sources](01-lindelof-hypothesis/lean/vendor/openai-math) retain their [Apache 2.0 license](01-lindelof-hypothesis/lean/vendor/openai-math/LICENSE).
