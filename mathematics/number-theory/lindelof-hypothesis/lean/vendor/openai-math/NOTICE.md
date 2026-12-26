# OpenAI mathematical library for Lean

This directory contains a source subset of [openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean),
commit `0a7d702ba75db81ba09de7600adeefcd637588c1`. Its Lean code is
licensed under the Apache License, version 2.0. See [LICENSE](LICENSE).
The original sources were checked against the Git blob IDs in that commit.
The library supplies substantial mathematical proofs. All their dependencies
here are rebuilt from source against the project's Lean and Mathlib versions.

The subset contains the finite arithmetic comparison, its construction with
unbounded gain, the qualitative prime distribution argument, rounding,
the Gaussian explicit formula and the lemmas on dominant frequencies and
interval packing. It excludes the final zero-location theorems. The selection
file ends after the auxiliary lemmas. The application to averaged prime
sums and the deduction of Lindelöf are in the Math Papers modules.

The local port to Lean 4.36 marks changed source files in their first line.
It updates module boundaries, imports, renamed APIs, coercions and proof
elaboration. In `AngularWidth.lean` it derives the radial decomposition
directly from the Gaussian Fourier integral and the polar decomposition of
Haar measure. This removes the dependence on the perceptron library.
Upstream uses local instances to pass groups of lemmas. The style linter
for concrete instance binders is disabled for this library alone.

The project files DominantAverage.lean and AveragedCriterion.lean adapt the
selection argument in Primes/Select/Proof.lean to finite dilation averages.
RationalComparison.lean specializes the bounds in Activation/Theorem.lean
and Comparison/UnboundedGain.lean to the rationals. The averaging, the
rational prime series and the argument using zero-free horizontal windows
are developed in this project. The upstream library supplies the arithmetic
and geometric comparison and the analytic estimates named above.
