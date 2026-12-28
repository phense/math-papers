# Statement and proof audit

2026-12-28 · [Verification guide](../README.md#verify-the-proof) · [Manuscript](../paper/abel-nicolas-errors.md) · [Axiom lists](Axioms.txt) · [Module table](Modules.tsv)

## From the arithmetic definitions to the estimated quantities

The independent package uses Lean 4.36.0. All names below lie in
`MathPapers.AbelNicolas` except where qualified. The
[public conclusion](../lean/AbelNicolasErrors/Results.lean) is a proposition
with 27 fields. Its proof `results_of_rh` takes exactly one argument, the
Mathlib proposition `RiemannHypothesis`. No numerical zero list,
simplicity, linear independence, density assumption, estimate of the
modified product or free choice of a candidate law occurs in the type.
The [expanded checks](../lean/checks/Statements.lean) import this
conclusion without the closed applications. The last four checks use
only a proof of `Results` and the variables and inequalities from the
corresponding statements. They project six fields without assuming RH
again or applying separate theorems about the arithmetic functions.

| Mathematical statement | Lean declarations and audit |
|---|---|
| Counting and product errors | [Arithmetic](../lean/AbelNicolasErrors/Arithmetic.lean), `counting_formula` and `product_formula`. Expanding the floor, primes, integral and reciprocal in the type checks the value at a prime and the constant at 2. Real logarithms in Lean are total. Only the ray from log 3 is used for joint arithmetic observations. |
| Counting profile | `X_eq` identifies the specialization `R 2 (2/b) 2` of Hense's signed remainder. The first subtraction is empty and the Möbius sign at 2 is negative. `abel_rate` uses `profile_rate` with exponent 2 and initial value `2/b`. The argument yielding this specialization from the integrated explicit formula is also given in the paper. |
| Profiles and inversion | [Kernel](../lean/AbelNicolasErrors/Kernel.lean) and [Profiles](../lean/AbelNicolasErrors/Profiles.lean). `abel_sum` and `nicolas_sum` are complex unordered sums with a real value coerced to complex at every group element. `character_freq` and `frequency_one` identify each exponential in the statement checks. `shifted_sum` justifies integration. `profile_recovery` covers both real-time directions for every real argument. The extra Fubini proof for bounded paths in the text is explanatory. |
| Future estimate | [Tail](../lean/AbelNicolasErrors/Tail.lean), [Remainder](../lean/AbelNicolasErrors/Remainder.lean), [Forward](../lean/AbelNicolasErrors/Forward.lean). `weighted_identity` gives (27) pointwise for $u>\log 2$ in Lean. On the common ray $u\ge\log 3$ the ordinary logarithms in the paper are defined. `weighted_bound` gives the eventual majorant. `forward_rate` compares with the fixed kernel. `forward_stability` transfers a majorant on a ray, and `nicolas_rate` deduces the product profile. Nicolas's explicit constants are an external comparison only. |
| Past estimate | [Past](../lean/AbelNicolasErrors/Past.lean). `past_integrable` restricts the integral to the requested interval. `past_identity` retains the initial value and the endpoint factor. `past_bound` quantifies over each fixed starting point at least log 3, then over sufficiently large arguments. The threshold may depend on the starting point. The expanded check includes the sign of the integral. |
| Law | [Distribution](../lean/AbelNicolasErrors/Distribution.lean). `joint_mean` tests every continuous real function at each fixed lag with both starting arguments at least log 3. `joint_distribution` characterizes the probability by bounded continuous tests. `support_eq` uses the image of the whole orbit closure. The projection described in [Section 8.1](../paper/abel-nicolas-errors.md#81-statements-with-an-explicit-hypothesis) forgets additional copies and speeds in the formal group. It leaves the image and the pushed probability unchanged. |
| Second moments | [Moments](../lean/AbelNicolasErrors/Moments.lean) and [Correlation](../lean/AbelNicolasErrors/Correlation.lean). `means`, `variances`, `covariance_zero` and `correlation_zero` concern the image probability. The expanded check uses the two probability variances in the denominator, both signs of each zero and squared multiplicity. `conjugate_bound` and `correlation_bounds` use the total reciprocal mass. |
| Time shifts | [Lag](../lean/AbelNicolasErrors/Lag.lean). `Results.lag` uses `cross_series` with the real part of each complex product. `Results.lag_formula` gives the cosine and sine coefficients of (37). `Results.equal_autocovariance` equates the two Haar integrals in (40). `cross_deriv` differentiates the series, `lag_derivative` evaluates its slope at zero, and `lag_direction` compares both signs of a sufficiently small lag with zero. `mean_square_gap` and `sixth_bounds` give the positive mean square gap. |
| Truncation | [Windows](../lean/AbelNicolasErrors/Windows.lean) and [Cutoff](../lean/AbelNicolasErrors/Cutoff.lean). `window_deviation` and `omitted_tail` separate the two sources of error. `Results.short_windows_fail` uses the diverging deficit of Theorem 5. For $u>0$, `short_windows_fail_of_deficit` rewrites $e^{L(u)/2}/u$ as $\exp(-(2\log u-L(u))/2)$ and applies `short_windows_fail`. The continuity and eventual length bounds are unchanged. `Results.windows` uses `sharp_windows` for the two equivalences in (41). |

## Integral existence and the endpoint

The bound $|X(v)-2|\le4$ holds eventually. To cover earlier
starting points, `X_bounded` takes a bound on the compact
interval from $\log 2$ to the start of the eventual estimate and takes
its maximum with 4. Call this constant $C$. For $u\ge\log 3$ and
$t>0$, the ratio $u/(u+t)$ is in $(0,1]$. Thus the weighted and fixed
future integrands have respective majorants $C e^{-t/2}$ and
$(C+2)e^{-t/2}$. The finite past only needs local integrability.

| Integral | Proof | Projection from `Results` |
|---|---|---|
| Weighted future in (3) | `weight_int` | `future_integrable` gives `IntegrableOn` for every $u\ge\log 3$. |
| Finite past in (3) | `past_integrable` | `past_integrable` gives `IntervalIntegrable` for every $u\ge s\ge\log 3$. |
| Fixed future in (8) | `future_X_int` | `forward_integrable` gives `IntegrableOn` for every $u\ge\log 3$. |

All three predicates are explicit. An equation between values of
totalized Bochner integrals alone would not ensure integrability.
The [statement checks](../lean/checks/Statements.lean) expand both
weights and the past density. A separate endpoint test instantiated
both closed applications at $u=s=\log 3$. A zero-length window also
satisfies the general failure criterion, since $2\log u$ tends to infinity.

## Two ways of closing the proposition

The [prime-sum application](../lean/AbelNicolasErrors/FromPrimes.lean)
specializes the above implication to `MathPapers.VonKochPrimeError.rh_from_prime_sums`.
The latter uses a prime at least one million and the pair of dilations
1 and 2, by `rh_of_pair_test` and `averaged_prime_test` in the published
[PrimeTests source](https://github.com/phense/published-papers/blob/36276967fa29b4339d96ed1c6cc76cd13a48bd5f/02-von-koch-prime-error/lean/VonKochPrimeError/PrimeTests.lean#L70-L74).
The [canonical application](../lean/AbelNicolasErrors/Canonical.lean)
uses `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` instead. Its extra
axiom has type `RiemannHypothesis`. These are substitutions into the
same theorem, with different logical dependencies. Neither substitution
is an argument from the recovery theorem back to RH.

The [numerical figure](../paper/figures/lag.png) illustrates finite sums.
The kernel replay checks the proof for the full series independently
of these calculations.

## Clean check on 2026-12-28

The release build used a fresh copy of the 29 package inputs. All 16
dependency revisions matched the [manifest](../lean/lake-manifest.json).
The table gives the compiler and the main libraries.

| Component | Revision |
|---|---|
| Lean 4.36.0, x86_64 Linux | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| FormalPapers | `5db6070952aefa02768874818dcfe51087ffacb2` |
| SignedAbelRemainder | `340817bb8517f64de4d47efda6e3130957d5ad5a` |
| VonKochPrimeError | `36276967fa29b4339d96ed1c6cc76cd13a48bd5f` |
| LindelofHypothesis | `30e956de5b79f0dc84ad4dcfb60275b1e37c311b` |

Reproduce from the [package root](../lean/lakefile.toml) with

```sh
LEAN_NUM_THREADS=12 lake --no-ansi build
lake env python3 -B checks/verify.py --jobs 12 --replay
```

The strict default build completed 13,243 jobs. The
[verification script](../lean/checks/verify.py) removes the package
build directory from the Lean search path, rejects any second copy,
scans the local library for placeholders and re-elaborates all 17
modules into an empty directory with warnings as errors. It then
compares statements and checks every token of the axiom lists.
There were no placeholders, errors or warnings. The
[kernel replay](../lean/checks/Replay.lean) checks that the proof
dependencies lie in the declared import closures, rejects unsafe
and partial declarations, verifies the identity and type of the extra
axiom when allowed, and replays the union at trust level zero. It checks
the type of every declaration again in the resulting environment.

```text
Checked 17 local modules and 56 distinct named theorems.
Checked 1/56, MathPapers.AbelNicolas.counting_formula
Checked 21/56, MathPapers.AbelNicolas.tail_primitive
Checked 41/56, MathPapers.AbelNicolas.lag_derivative
Axioms checked for 55 standard and 1 canonical roots.
Replayed 128583 declarations from an empty kernel.
Verified 56 theorems across 17 local modules.
```

The [verbatim axiom output](Axioms.txt) gives `propext`, `Classical.choice`
and `Quot.sound` for the first 55 roots. Only `Canonical.results` adds
the private RH axiom. The [module table](Modules.tsv) has the same 56
columns in the same order, with direct imports in the last column.
A dash means the module was outside that root's imports. Zero means
it was imported but contributed no declaration to that proof.
The top-level import module defines no theorem itself.
