# Independent Lean audit

Verified 2026-12-28. The [package](../lean/PolynomialLiCriterion.lean) is independent of every other local paper. Its 23 library modules occupy 2,374 lines, including imports and comments. The 149 explicit public declarations comprise 112 theorems, two lemmas, 30 definitions, four structures and one abbreviation. Generated projections and private helper proofs are not counted as public roots. The replay traverses dependencies of both statements and proofs.

## Reproduction

The compiler is Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The [Lake configuration](../lean/lakefile.toml) and [manifest](../lean/lake-manifest.json) use [FormalPapers](https://github.com/google-deepmind/formal-papers/tree/5db6070952aefa02768874818dcfe51087ffacb2) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Checked both active revisions. In the Lean package run

```sh
LEAN_NUM_THREADS=12 lake --no-ansi build
lake env python3 -B checks/verify.py --jobs 12 --replay
```

The Lake build ran from a fresh copy without local build products. It could use the worker's dependency and artifact caches. [The verifier](../lean/checks/verify.py) then removed the project build directory from the Lean search path and re-elaborated all 23 project modules in dependency order into an empty temporary directory. It enforced both implicit-parameter options off, `warn.sorry` on and warnings as errors. All original files and the fresh copy matched. There were zero errors, warnings or placeholders. The following lines are extracts from the successful run.

```text
Build completed successfully (9612 jobs).
Checked 23 modules and 149 distinct named declarations.
Axioms checked for 145 standard, 2 axiom-free and 2 canonical roots.
Replayed 72791 declarations from an empty kernel.
Verified 149 declarations across 23 local modules.
```

[Replay](../lean/checks/Replay.lean) also checks the typed dependency of each specialized theorem on the registered PaperLib declaration, rejects unsafe or partial declarations, checks import reachability and compares every type after reconstructing the union in a trust-level-zero kernel. The [local module table](Modules.tsv) is written to `.lake/PolynomialLiCriterion.tsv`. For each audited declaration it records the number of dependencies in each local module, including the root itself. A dash means that the module is outside the import closure. An initial run was interrupted after a list comparison detected 22 incorrect namespace prefixes in the audit file. The corrected file uses the original `MathPapers.MertensFareyLi` names. The verifier checks the source, print list and replay list for exact agreement before running the compiler.

## Axioms

The complete [print commands](../lean/checks/Axioms.lean) and [verbatim output](../lean/checks/Axioms.txt) cover every explicit public name. The output (SHA-256 `8aa590765f014311c45310a96a1e41e29b7e9bdea9c383f9c523e4ae6c826f6c`) matches the fresh re-elaboration byte for byte.

| Declarations | Count | Exact dependencies |
|---|---:|---|
| `PolynomialLi.BoundedGaps` and `PolynomialLi.Polygon.Idx` | 2 | None |
| All other declarations in [Core](../lean/PolynomialLiCriterion/Core.lean) and its local imports | 145 | `[propext, Classical.choice, Quot.sound]` |
| `PolynomialLi.Unconditional.polynomial_pos` and `PolynomialLi.Unconditional.polynomial_test` | 2 | `[propext, Classical.choice, Quot.sound, PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx✝]` |

A second print run with `-Dpp.privateNames=true` resolved the private axiom in both entries to `_private.PaperLib.NumberTheory.LSeries.RiemannHypothesis.0.PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx`. Every other name and dependency list was unchanged.

Only [Unconditional](../lean/PolynomialLiCriterion/Unconditional.lean) instantiates the [registered axiom](https://github.com/google-deepmind/formal-papers/blob/5db6070952aefa02768874818dcfe51087ffacb2/PaperLib/NumberTheory/LSeries/RiemannHypothesis.lean#L183) of type `RiemannHypothesis`. No theorem about failure assumes the truth of RH. The standard part proves conditional statements and equivalences, without proving RH or its negation.

## Comparison with the mathematical statements

The fifteen [independent type comparisons](../lean/checks/Statements.lean) import only the core. They spell out the conjecture using the actual zeros of the Riemann zeta function with its exceptional arguments, the multiplicity index, the real sum, the generating function, the valid-index guard, the counts in half-open intervals and the two limits. In particular one comparison binds the same maximal radius and full fiber before quantifying over the polynomials.

| Statement | Checked declaration or field | Scope and interpretation |
|---|---|---|
| Square pilot | `square_recurrence`, `square_failure`, `square_criterion` | The count is over roots $k$ in $(0,N]$. Failure has strict threshold $1/2$. |
| Remainder | `admissible_iff_two_terms`, `term_bound`, `Dominant.gap` and `Dominant.remainder` | All absolute real sums exist. The error bound uses any fixed $1<r<M$ dominating every nonmaximal radius. |
| Sampling | `index_pos_iff`, `index_tendsto`, `sampling_polynomial` and `sampling_modular` | `Int.toNat` maps nonpositive values to zero. The guard excludes them and growth makes them irrelevant to the limits. |
| Theorem 1 | `polynomial_li_criterion`, `polynomial_limits`, `modular_criterion` and `modular_failure` | `Dominant.greatest` is an attained maximum. `Dominant.mem` retains every tied index. `Failure.gaps` and `BoundedGaps.blocks` give the block bound. `density_of_blocks` gives the liminf bound $1/B$ for that same block length. `Failure.density` gives positivity. The root is a real power of $\max(1,-L_n)$. |
| Theorem 2 | `admissible_points_iff`, `universal_iff_modular`, `finiteTest_iff_modular`, `modular_multiset_failure` | Positive degree and leading coefficient are explicit. Real-part support reflection suffices. The two equivalences use index types in `Type`. The quantitative transfer works in every universe. |
| Counterexamples | `finite_obstruction`, `Polygon.liSum_eq_card`, `endpoint_example` | A missing modulus gives $4m$ points indexed by two Booleans and one residue. Two permutations certify both symmetries. All points are off the line and nonreal. The endpoint example gives the strict opposite inequality at every order. |
| Theorem 3 | `Dominant.cluster_iff`, `Dominant.profile_gaps` | The orbit on the right uses integer exponents, the sequence on the left eventually positive natural exponents. Each neighborhood is hit with bounded gaps. |
| Classical coefficients | `liCoeff_eq`, `hasFPowerSeriesAt_liGeneratingFun`, `liCoeff_succ_eq_iteratedDeriv` and `liCoeff_eq_derivative_at_one` | The kernel identifies the sum at order $n+1$ with degree $n$ of the logarithmic derivative generating function. The [substitution](../lean/PolynomialLiCriterion/Derivative.lean) gives Li's original derivative at one, including division by $n!$. |
| RH inputs | `liCoeff_pos_of_rh`, `polynomial_pos_of_rh`, `polynomial_failure` | The forward statements take RH explicitly. The quantitative converses take its negation. Neither is supplied as a proof argument to an equivalence. |

The article gives a rational-basis and exponential-sum proof for the finite torus. [The Lean proof](../lean/PolynomialLiCriterion/Intersective.lean) instead uses the positive-density difference-set theorem of PaperLib and then translates to an attained value. The zero-constant case goes directly through [compact groups](../lean/PolynomialLiCriterion/Recurrence.lean). The modular criterion supplies its own sample recurrence. The abstract `Sampling` predicate is not an extra premise of the polynomial results.

## Reuse and simplifications

The [transform](../lean/PolynomialLiCriterion/Transform.lean), [zeta specialization](../lean/PolynomialLiCriterion/Zeta.lean) and [Taylor normalization](../lean/PolynomialLiCriterion/Taylor.lean) adapt Hense's [public Lean file](https://github.com/phense/published-papers/blob/4db1a80729ee85951ea8ab1a1013e68970f2a22b/mathematics/number-theory/mertens-farey-li/lean/MertensFareyLi/LiCriterion.lean), under CC BY 4.0. They preserve the coefficient convention. The finite roots of unity replace the earlier trigonometric positivity proof. The product $(1-w^{n+1})(1-w^{-n-1})/2$ gives the paired majorant directly on a smaller positive disk. This loses no Taylor coefficient. The uniform tail in the main theorem still uses the original separating radius $r$. The general family and polygon proofs import no zeta specialization.
