# Lean verification and statement comparison

2026-12-27 · [Verification guide](../README.md#verify-the-proof) · [Lean package](../lean/FareyFourthMoment.lean) · [Exact output](Axioms.txt) · [Module map](FareyModules.tsv)

## Reproduction

In the [package directory](../lean/) run

```sh
lake build
lake env python3 checks/verify.py --jobs 12 --replay
```

[The driver](../lean/checks/verify.py) removes the package build from the Lean search path. It elaborates every local module in dependency order into an empty temporary directory with implicit binders disabled, warnings fatal and placeholder warnings enabled. Only the compiled external dependencies and Lean remain visible. It runs the [formula comparisons](../lean/checks/Statements.lean), checks every axiom list against its expected value, and matches the names and order to the [replay roots](../lean/checks/Replay.lean). To replay the ordinary build separately use `lake env lean checks/Replay.lean`. The latter writes `.lake/FareyModules.tsv`.

## Recorded run

The Lean package depends on [FormalPapers](https://github.com/google-deepmind/formal-papers/tree/5db6070952aefa02768874818dcfe51087ffacb2) by Git revision, with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Lean 4.36.0 reported compiler revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.

* Default build with 12 threads, 10,178 Lake jobs, successful. The independent re-elaboration from source passed for 87 local modules including the entry point. Zero placeholders, no warnings or errors.
* Expanded statements and thirteen groups of axiom queries passed on both builds. The [transcript](Axioms.txt) contains the actual output of all 249 queries. The [module map](FareyModules.tsv) has one column per theorem. A dash means the module was outside its imports, a zero means imported without a dependency, and a positive number counts the declarations in that proof closure. The canonical module is outside all 213 standard columns.
* The replay traversed each theorem's transitive type and value dependencies, including the other members of mutual inductive types. It rejected unsafe and partial dependencies, checked every owner against the transitive imports and validated every axiom against the appropriate list. It then replayed the union at trust level zero in an empty Lean kernel environment and compared the resulting types. The independent re-elaboration and the default build produced identical axiom lists. The replay used the re-elaborated sources. The final lines on the clean build were

```text
Axioms checked for 213 standard and 36 canonical roots.
Replayed 66057 declarations from an empty kernel.
Verified 249 theorems across 87 local modules.
```

The standard list is `[propext, Classical.choice, Quot.sound]`. It applies to statements with an explicit RH premise, those under the weaker summability premise, and results independent of both. The [separate instances](../lean/FareyFourthMoment/Canonical.lean) have the list `[propext, Classical.choice, Quot.sound, PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx✝]`. The checker verifies the private axiom's registration and type `RiemannHypothesis`. Its inclusion is an additional mathematical assumption. Replaying a dependency on an axiom does not prove that axiom.

## Comparison with the mathematical proofs

| Assertion | Formal interpretation |
|---|---|
| Counting and scaling | [Statements](../lean/checks/Statements.lean) unfolds the positive count and the totient sum. It restates the limits with fourth powers divided by the cube of the order, the explicit profile and the reduced-residue sum starting at one. All asymptotics use natural orders tending to infinity. |
| Complement of the rational cells | [Minor](../lean/checks/Minor.lean) proves the exponent 59/60 under RH. The predicate `Away` allows equality with a center and includes the outer boundary. The integral result permits measurable subsets and a continuous test. [SecondMoment](../lean/FareyFourthMoment/SecondMoment.lean) carries the needed proof from Hense [1, Theorems 3.1 and 3.3] as cited in the [paper](../paper/farey-fourth-moment.md#references), in its own namespace. |
| Joint profile estimate | [Profile](../lean/checks/Profile.lean) and [Limits](../lean/checks/Limits.lean) prove the count by numerator, continuity, conditional decay, integrability and positivity. The two sides use opposite signs. The integrated error is the fourth power of the joint norm with respect to N times Lebesgue measure. Its explicit bound is twice the fourth power of 23 times the control constant, divided by the fourteenth power of H. |
| Spatial limits | [Spatial](../lean/checks/Spatial.lean) checks weak convergence of finite measures on the real line supported on the closed interval, and of their pushforwards to the additive circle of period one. The interval separately tests both endpoints. The periodic version needs equality of the endpoint values. The zero-index term of each infinite sum vanishes. The total is expressed as twice the profile integral times the real part of the quotient of complex zeta values. |
| Moving denominators | [Omission](../lean/FareyFourthMoment/Omission.lean) takes the complement of actual moving cells. [Relative](../lean/checks/Relative.lean) tests a sequence of individual oriented cells after multiplication by the fifth power of the denominator. The relative statement needs only eventual boundedness of total mass. |
| Sufficient condition | [Blocks](../lean/checks/Blocks.lean) and [Threshold](../lean/checks/Threshold.lean) quantify over a nonnegative fourth-power summable envelope dominating all the normalized dyadic maxima, which is equivalent to taking those maxima themselves. The power-bound corollary assumes an exponent in the half-open interval from 0 to 3/4. |
| Necessity and sharp upper bound | [Converse](../lean/checks/Converse.lean) checks boundedness implications, the equivalent upper bound in eventual epsilon form, both weak limits and the necessary little-oh bound. Lean's totalized integral cannot produce a spurious case, since the assumed upper bound yields bounded mass, then integrability and positivity. The finite jump identity includes the last jump. |
| Nonconstant test and initial rate | [Relative](../lean/checks/Relative.lean) checks the first cosine ratio. [Rate](../lean/checks/Rate.lean) checks the first two-order argument with the test quantified inside the eventual bound and the exponent strictly between 0 and 1/3. |
| Paired estimate | [Pairing](../lean/checks/Pairing.lean) checks the increment, the weighted bound, the pairing that fixes the two endpoints, and the factor 910 in the finite two-order estimate. The three theorems `paired_rate_of_rh`, `paired_circle_rate_of_rh` and `paired_total_rate_of_rh` give every exponent strictly between 0 and 1/2. Interval tests need continuity, the size bound and the Lipschitz bound on the interval. Equality of endpoint values yields the circle version. The constant and order threshold precede the choice of test. The three canonical rate corollaries use these stronger versions. |
| Increments and profile decay | [Relative](../lean/checks/Relative.lean) checks both signs, the unconditional estimate at zero and the decay obtained by first holding the rotation cutoff fixed. The increment estimates also cover denominators greater than the order. |
| Finite coefficient estimate | [Prefix](../lean/checks/Prefix.lean) checks the Cauchy kernel, the row estimate, truncated Perron inversion on dilations, the contour shift and the power bounds. The [expanded statement](../lean/checks/Statements.lean) of Lemma 8 uses natural division for $\lfloor N/k\rfloor$. Once RH and a positive loss are fixed, one constant works for every $N\ge4$, all real coefficients bounded by one and every $B\ge1$ bounding all their initial sums in modulus. |
| Two rotations | [The rational value](../lean/FareyFourthMoment/RootHeight.lean) allows denominators larger than the order. The [rotation close to zero](../lean/FareyFourthMoment/RootProfile.lean) recovers the first assertion of (67) with a single constant over all real $t\ge1$. The proof gives the forward estimate independently and makes no use of its converse. |
| Moving density | [Variation](../lean/FareyFourthMoment/Variation.lean) gives the sum of the integral of the absolute difference and the missing mass. The earlier theorem `variation_of_rh` has $0<p<1/3$. The theorem `root_variation_of_rh` in the [prefix checks](../lean/checks/Prefix.lean) gives (65) for $0<p<1/2$. All [expanded formulas](../lean/checks/Statements.lean) for the moving approximation use $S\ge1$ and $4S^2\le N\le8S^2$. The measure in the comparison has density $N$ times `spread`. |
| Tests, cutoffs and tails | In [the remaining variation checks](../lean/checks/Variation.lean), `measurable_rate_of_rh` quantifies over both the window size and the bounded Borel test after fixing the constant and order threshold. The test may depend on both parameters, including the indicator of an arbitrary Borel set. The integral tail uses the auxiliary order $\lceil4T^2\rceil$. The relative estimate for each original cell uses that tail at $T=H$ and the error in (32). Both exponents are $2p$, strictly below one. |

The audit concerns the named mathematical theorems and their dependencies. Python computations, figures, literature judgments and the typeset manuscript are outside the kernel.
