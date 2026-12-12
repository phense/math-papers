---
name: paper-research
description: Develop and challenge the mathematical contribution of a math-papers manuscript. Use when selecting a proof, improving a theorem, or assessing a substantive revision before publication. Skip for typesetting, copy edits and routine builds.
---

# Research standard for mathematical papers

## Before choosing a proof

State the target with its quantifiers, domain, exceptional cases and hypotheses.
Look for the same result under equivalent formulations in primary sources and Lean libraries.
Read the relevant proofs and declarations. Compare their ranges, constants, assumptions and
computational requirements with the target. Identify a question the existing proofs leave open.

## Work through competing arguments

For a difficult step, normally try three to five genuinely different approaches when available.
Take each far enough to derive a useful lemma, exhibit a counterexample or identify the exact
obstruction. Several choices of a numerical cutoff count as one approach.

Give algebraic structure the first serious attempt where it fits. Look for an invariant, symmetry,
factorization, descent or change of representation that explains why the result holds.
Compare it with direct analytic estimates, elementary arguments and certified computation as
appropriate. Judge each on the same grounds, including the strength of the conclusion, assumptions,
clarity of the decisive step, reusable results and cost of verification. Prefer the clearer
structural proof when the conclusions and assumptions are comparable. A short proof that hides
the main difficulty in an imported theorem still carries that theorem's assumptions.

Keep a working proof while testing improvements. If a search dominates it, try to prove a uniform
bound or classify the exceptions structurally. A finite check is rigorous when its coverage and
execution are proved. State exactly what it covers and prove how the remaining cases follow.
Separate the general argument from the finite verification so each can be checked independently.

## After the first complete proof

Make a separate research pass before finalizing the manuscript. Revisit the most expensive or
least explanatory step, even when Lean already accepts it. Pursue the most promising improvement
through its decisive argument. For instance, trace a global hypothesis to the precise inequality
used, try to prove that inequality directly, or retain an error term to obtain an unconditional
statement. Check whether a stronger lemma applies beyond the original problem. Test boundary
cases and look for equality examples before claiming sharpness.

Compare the resulting statement and method with the closest sources again. Distinguish a known
theorem, a new proof, a stronger bound and a Lean formalization. A fruitless search alone cannot
establish priority.

Read the final Lean types alongside the manuscript. Check explicit premises as well as
`#print axioms`. An unproved intermediate lemma passed as an argument makes the result conditional.
Try to discharge it. If it remains open, state the precise implication proved and where the
argument stops. Rebuild and audit any changed proof.

Finish when the strongest defensible version has been checked and the remaining promising
alternatives have concrete obstacles. In the handoff, briefly explain the contribution, the
decisive tradeoff and any remaining assumptions or computations. Keep failed attempts out of
the manuscript unless they establish a useful limitation.
