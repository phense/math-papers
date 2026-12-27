# Lean verification of the Mertens, Farey and Li criteria

2026-12-27 · [Verification guide](../README.md#verify-the-proof) · [Manuscript](../paper/mertens-farey-li.md) · [Axiom transcript](Axioms.txt) · [Module map](MertensFareyLi.tsv)

## Result

The [equivalence of twelve propositions](../lean/MertensFareyLi/Core.lean#L45) uses only `propext`, `Classical.choice` and `Quot.sound`. The core module excludes the RH registration even from its transitive imports. The [separate corollaries](../lean/MertensFareyLi/Unconditional.lean) each use the same additional PaperLib axiom of type `RiemannHypothesis`. That registration does not certify an external proof of RH.

| Module | Lines | Public definitions | Public theorems and lemmas | Axioms |
| --- | ---: | ---: | ---: | --- |
| [MertensBounds](../lean/MertensFareyLi/MertensBounds.lean) | 1421 | 1 | 17 | Standard |
| [FareyFranelLandau](../lean/MertensFareyLi/FareyFranelLandau.lean) | 2219 | 5 | 23 | Standard |
| [LiCriterion](../lean/MertensFareyLi/LiCriterion.lean) | 1564 | 5 | 30 | Standard |
| [Core](../lean/MertensFareyLi/Core.lean) | 78 | 0 | 1 | Standard |
| [Unconditional](../lean/MertensFareyLi/Unconditional.lean) | 112 | 0 | 14 | Standard plus RH |
| [Root](../lean/MertensFareyLi.lean) | 4 | 0 | 0 | Imports only |
| Total | 5398 | 11 | 85 | 82 standard and 14 with RH |

The count covers named public source declarations. It excludes private lemmas, generated infrastructure and the check files. Private lemmas used by a public statement are included in the replay. The standard group contains 71 theorems and 11 definitions. Calling all 96 entries theorems would be incorrect.

## Reproduction

From the [Lean package](../lean/) with Python 3.10 or later, run

```sh
LEAN_NUM_THREADS=12 lake build
lake env python3 -B checks/verify.py --jobs 12 --replay
```

[verify.py](../lean/checks/verify.py) removes the package build from the search path and rejects a second visible package copy. It re-elaborates all six local modules in topological order in an empty temporary directory, using cached libraries from the pinned manifest. It sets `autoImplicit=false`, `relaxedAutoImplicit=false`, `warn.sorry=true`, `warningAsError=true` and `pp.unicode.fun=true`. It checks the source inventory against every `#print axioms` and checks the resulting names and axiom lists against the replay roots. It rejects placeholders and evaluation shortcuts in the library sources. Running without `--replay` stops after the statement and axiom comparisons.

Lean 4.36.0 completed 9,672 Lake jobs with twelve threads. All statement checks and axiom queries passed without warnings, errors or admissions. Re-elaboration reproduced the 96 axiom entries and the dependency table. The replay reported the following counts.

```text
Axioms checked for 82 standard and 14 canonical roots.
Replayed 70285 declarations from an empty kernel.
Verified 96 declarations across 6 local modules.
```

[Replay.lean](../lean/checks/Replay.lean) traverses the constants used by each root's type and value, including mutual inductive families. It rejects unsafe or partial declarations. The sole extra axiom must resolve through PaperLib's registry to `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` and have exactly type `RiemannHypothesis`. Its presence and the import of `PaperLib.NumberTheory.LSeries.RiemannHypothesis` are required precisely for the fourteen roots in `Unconditional`. All other roots must exclude both. The union is replayed with Lean's `Lean.Replay` into a new kernel environment at trust level zero. The kernel creates the quotient operations when adding `Quot`. The check verifies the presence and type of every result, including those operations.

The replay writes `.lake/MertensFareyLi.tsv`. Each row is a local module. Each declaration column counts the constants owned by that module in its transitive dependency closure. A zero denotes an imported module with no constant used. A dash denotes a module outside the transitive imports of the root's defining module. The final field lists direct imports other than `Init`. The header agrees with the [unaltered query outputs](Axioms.txt). For the combined equivalence the map records 25 constants from MertensBounds, 133 from FareyFranelLandau, 63 from LiCriterion and one from Core, with Unconditional absent. The map omits external module rows for readability. The traversal and replay include their required constants.

## Matching the manuscript to Lean

[Statements.lean](../lean/checks/Statements.lean) imports only `MertensFareyLi.Core`. It expands the RH predicate, sums, ordinary convergence, real infimum in `EReal`, totient cardinality, weak count and the real zero sum over the multiplicity index. Each example must elaborate at the independently specified type. This tests the interface. It does not duplicate the proofs.

| Paper | Formal result and range |
| --- | --- |
| Proposition 2.1 | [Forward](../lean/MertensFareyLi/MertensBounds.lean#L204) requires $0<\theta<1$. [Reverse](../lean/MertensFareyLi/MertensBounds.lean#L335) allows $\theta=1$. Both require a nonnegative constant. |
| Theorem 2.2 | [Reciprocal sum](../lean/MertensFareyLi/MertensBounds.lean#L384), [unconditional lower bound](../lean/MertensFareyLi/MertensBounds.lean#L495), [abscissa](../lean/MertensFareyLi/MertensBounds.lean#L551) and [ordinary convergence](../lean/MertensFareyLi/MertensBounds.lean#L559). The half-plane is open. No boundary or absolute-convergence claim. |
| (9)–(11) | [Squarefree cardinality](../lean/MertensFareyLi/MertensBounds.lean#L582), [floor sum](../lean/MertensFareyLi/MertensBounds.lean#L724), [uniform bound](../lean/MertensFareyLi/MertensBounds.lean#L778), [conditional asymptotic](../lean/MertensFareyLi/MertensBounds.lean#L1036) and [uniform existential constant](../lean/MertensFareyLi/MertensBounds.lean#L1381). |
| Theorem 3.1 | [Count at a rank](../lean/MertensFareyLi/FareyFranelLandau.lean#L76), [cross integral](../lean/MertensFareyLi/FareyFranelLandau.lean#L494), [mean](../lean/MertensFareyLi/FareyFranelLandau.lean#L714), [second moment](../lean/MertensFareyLi/FareyFranelLandau.lean#L783) and [Franel identity](../lean/MertensFareyLi/FareyFranelLandau.lean#L970). The centered constant follows by expanding the square. |
| Theorem 3.2 | [Gap at zero](../lean/MertensFareyLi/FareyFranelLandau.lean#L127), [exponential sum](../lean/MertensFareyLi/FareyFranelLandau.lean#L1222), [discrete inequality](../lean/MertensFareyLi/FareyFranelLandau.lean#L1400), [signed integral](../lean/MertensFareyLi/FareyFranelLandau.lean#L1438) and [continuous inequality](../lean/MertensFareyLi/FareyFranelLandau.lean#L1573). Only the discrete inequality starts at two. |
| Theorem 3.3 | [Discrete second](../lean/MertensFareyLi/FareyFranelLandau.lean#L2091), [discrete first](../lean/MertensFareyLi/FareyFranelLandau.lean#L2135), [continuous second](../lean/MertensFareyLi/FareyFranelLandau.lean#L2157) and [continuous first](../lean/MertensFareyLi/FareyFranelLandau.lean#L2198) are four separate equivalences. |
| Theorem 4.1 | [Definition](../lean/MertensFareyLi/LiCriterion.lean#L59), [summand bound](../lean/MertensFareyLi/LiCriterion.lean#L306), [absolute convergence](../lean/MertensFareyLi/LiCriterion.lean#L338), [first coefficient](../lean/MertensFareyLi/LiCriterion.lean#L348), [cutoffs](../lean/MertensFareyLi/LiCriterion.lean#L392), [Taylor series and derivatives](../lean/MertensFareyLi/LiCriterion.lean#L913-L935). The ordered complex truncations are explained by conjugation in the text. |
| Theorem 4.2 | [Strict positivity](../lean/MertensFareyLi/LiCriterion.lean#L960), [arbitrary negative thresholds](../lean/MertensFareyLi/LiCriterion.lean#L1281) and [three equivalences](../lean/MertensFareyLi/LiCriterion.lean#L1541-L1561). The antecedents are exactly RH and its negation. |
| Section 5 | [Combined list](../lean/MertensFareyLi/Core.lean#L45) and [expanded list](../lean/checks/Statements.lean#L84). The zero index is included in the range for boundedness, with $\lambda_0=0$. |

The printed derivations supply intermediate calculations beyond the exported theorem statements. Examples include the sharper factor after (5), the integrated Perron argument leading to (8), the general test-function identity (15), the conversion to Li's logarithmic derivative at one in (34), and the decimal intervals in (35)–(36). The Lean audit certifies the named results at their displayed types. It does not claim that every intermediate calculation or a picture has a separate Lean declaration.

### All fourteen applications of the RH registration

Read each proof in [Unconditional](../lean/MertensFareyLi/Unconditional.lean#L23) against the explicit premise it fills. The remaining arguments are as follows.

| Lines | Applications | Parameters and endpoint |
| --- | ---: | --- |
| [26–44](../lean/MertensFareyLi/Unconditional.lean#L26-L44) | 3 | $M$ for real $x\ge1$, and $R$ both asymptotically and uniformly for integral $N\ge1$. Each requires $\epsilon>0$. |
| [47–57](../lean/MertensFareyLi/Unconditional.lean#L47-L57) | 2 | Equality of abscissae and convergence at each complex $s$ with $\mathrm{Re}(s)>1/2$. |
| [60–71](../lean/MertensFareyLi/Unconditional.lean#L60-L71) | 2 | Squarefree error for each $\epsilon>0$, asymptotically and uniformly for $x\ge1$. |
| [74–95](../lean/MertensFareyLi/Unconditional.lean#L74-L95) | 4 | The four asymptotic Farey bounds for integral orders and $\epsilon>0$. |
| [98–110](../lean/MertensFareyLi/Unconditional.lean#L98-L110) | 3 | Strict positivity at $n\ge1$, nonnegativity including $n=0$, and boundedness on the entire range. |

The existence of a constant here carries no numerical value. The separate unconditional squarefree bound (10) has the numerical constant three and belongs to the standard group. The TFAE list contains neither squarefree bound.

## Imported mathematics

* [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/RiemannZeta.lean#L185-L186) excludes the trivial zeros and the pole from its precise definition of RH.
* [TauCeti at d91980b](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/LSeries/Convergence.lean#L88-L89) defines convergence by successive partial sums and [the abscissa](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/LSeries/Convergence.lean#L184-L185) by an infimum of real abscissae. Its [entire completion](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/LFunctions/Zeros/Completion/RiemannZeta/Basic.lean#L44-L62) has value one at zero and one.
* PaperLib at `5db6070952aefa02768874818dcfe51087ffacb2` supplies [Littlewood's equivalence](https://github.com/google-deepmind/formal-papers/blob/5db6070952aefa02768874818dcfe51087ffacb2/PaperLib/NumberTheory/MoebiusAsymptotics/LittlewoodRH.lean#L737-L778), [the positive Farey count](https://github.com/google-deepmind/formal-papers/blob/5db6070952aefa02768874818dcfe51087ffacb2/PaperLib/NumberTheory/Farey/Discrepancy.lean#L202-L203), [the corresponding discrepancy](https://github.com/google-deepmind/formal-papers/blob/5db6070952aefa02768874818dcfe51087ffacb2/PaperLib/NumberTheory/Farey/Discrepancy.lean#L276-L277), [the multiplicity index](https://github.com/google-deepmind/formal-papers/blob/5db6070952aefa02768874818dcfe51087ffacb2/PaperLib/NumberTheory/ExplicitPrimeAbundancy/HadamardZeta.lean#L495-L512), [the paired expansion](https://github.com/google-deepmind/formal-papers/blob/5db6070952aefa02768874818dcfe51087ffacb2/PaperLib/NumberTheory/ExplicitPrimeAbundancy/HadamardZeta.lean#L1407-L1458), [the sum of the real parts of the reciprocal zeros](https://github.com/google-deepmind/formal-papers/blob/5db6070952aefa02768874818dcfe51087ffacb2/PaperLib/NumberTheory/ExplicitPrimeAbundancy/ZetaZeroSum.lean#L182-L185), [unbounded positive ordinates](https://github.com/google-deepmind/formal-papers/blob/5db6070952aefa02768874818dcfe51087ffacb2/PaperLib/NumberTheory/ColossallyAbundant/ZetaZeroOrdinates.lean#L325-L332) and, separately, [the RH registration](https://github.com/google-deepmind/formal-papers/blob/5db6070952aefa02768874818dcfe51087ffacb2/PaperLib/NumberTheory/LSeries/RiemannHypothesis.lean#L183).
