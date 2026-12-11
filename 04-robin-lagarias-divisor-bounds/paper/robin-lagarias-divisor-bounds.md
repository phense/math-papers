# Robin's and Lagarias's Sum-of-Divisors Inequalities Equivalent to the Riemann Hypothesis in Lean 4

**Author:** Peter Hense
**Date:** 2026-12-11
**PDF:** [`robin-lagarias-divisor-bounds.pdf`](robin-lagarias-divisor-bounds.pdf) · **LaTeX Source:** [`latex/main.tex`](latex/main.tex)

---

## Abstract

We formalize in Lean 4 (`v4.36.0`) a complete proof of Robin's (1984) criterion and Lagarias's (2002) elementary reformulation for the sum-of-divisors function $\sigma(n)$, establishing both their conditional derivation from `RiemannHypothesis` and their full bidirectional equivalences without any unproved Robin axioms. Our conditional core separates cleanly into modular components:

1. Explicit Riemann-Hypothesis bounds on the integrated Chebyshev function $\psi_1(t)$, $\psi(u)$, prime gaps $q' = \mathrm{nextPrime}(q)$, the Stieltjes–Abel Mertens tail $H_\psi(q)$, and a closed-form Abel lower bound `abelS2LB` for $\sum_{y < p \le q} p^{-2}$, proved directly from the explicit formula for $\psi_1$ without appealing to Schoenfeld's numerical zero tables;
2. The structural theory of colossally abundant (CA) numbers $N \ge 720{,}720$, including the exact CA–Chebyshev $\psi$-miracle identity that absorbs both $\log I(N) - \gamma - \log\log\log N$ and the $\psi - \theta$ discrepancy into nonpositive primewise terms;
3. Pure-`Nat` $10^{12}$-scaled kernel certificates (`decide +kernel`, zero `native_decide`) covering CA Regimes 0–2 ($q = 13$, $17 \le q \le 100{,}000$, and $100{,}000 \le q \le 200{,}000{,}000$) as well as Lagarias's inequality on all $2 \le n \le 5040$;
4. A zero-calculus asymptotic Regime 3 analysis ($q \ge 200{,}000{,}000$) proving $G(N) < e^\gamma$ for all CA numbers $N > 5040$, hence $\sigma(n) < e^\gamma n \log\log n$ for all $n > 5040$ (sharp at $n = 5040$) and Ramanujan's positivity criterion;
5. Lagarias's global bound $\sigma(n) \le H_n + e^{H_n}\log H_n$ ($n \ge 1$, equality at $n = 1$, strict for $n \ge 2$) together with a converse via DeTemple upper bounds and Nicolas's $\Omega_+$-oscillation applied to $\mathrm{lcm}(1, \dots, \lfloor y \rfloor)$.

Every declaration in `RobinLagariasDivisorBounds.Core` (148 public declarations) verifies strictly under `[propext, Classical.choice, Quot.sound]`, while `RobinLagariasDivisorBounds.Unconditional` instantiates all 8 main theorems via PaperLib's canonical 2026 RH proof pillar.

---

## 1. Introduction

Let $\sigma(n) = \sum_{d \mid n} d$ be the sum-of-divisors function and $I(n) = \sigma(n)/n$ the abundancy index. Grönwall's theorem [3] asserts that $\limsup_{n \to \infty} G(n) = e^\gamma$, where $G(n) := \sigma(n)/(n\log\log n)$ denotes Robin's quotient and $\gamma \approx 0.57721566$ is the Euler–Mascheroni constant [2]. Building on Ramanujan's [4, 11] analysis of generalized highly composite numbers under the Riemann Hypothesis (`RH`) [1] and Nicolas's [8] oscillation criterion for Euler's totient function, Guy Robin [9] proved that `RH` is equivalent to the explicit inequality

$$
\sigma(n) < e^\gamma n \log\log n \qquad \text{for all integers } n > 5040,
$$

which fails at $n = 5040$ since $\sigma(5040)/(5040\log\log 5040) \approx 1.79097 > e^\gamma \approx 1.78107$. In 2002, Jeffrey Lagarias [12] eliminated both the threshold $5040$ and the explicit constant $e^\gamma$ by reformulating Robin's bound in terms of the harmonic numbers $H_n = \sum_{k=1}^n \frac{1}{k}$: `RH` is equivalent to

$$
\sigma(n) \le H_n + e^{H_n}\log H_n \qquad \text{for all integers } n \ge 1,
$$

with equality at $n = 1$ and strict inequality for every $n \ge 2$.

Historically, proving Robin's inequality under `RH` has required checking colossally abundant (CA) numbers [5, 13, 14] against sharp estimates on $\theta(x) = \sum_{p \le x} \log p$ and $\psi(x) = \sum_{n \le x} \Lambda(n)$ due to Rosser–Schoenfeld [6] and Schoenfeld [7]. While PaperLib already contains conditional equivalence infrastructure and previously kept Robin's inequality as an unproved `megatheorem` axiom in an upstream pillars module, delivering a self-contained, standard-axiom Lean 4 proof of `RH ↔ Robin` and `RH ↔ Lagarias` addresses three main engineering challenges:

1. **Avoiding high-cutoff zero tables:** Schoenfeld's classical RH bounds rely on stored zero computations; we instead derive explicit bounds on $\psi_1(t)$, $\psi(u)$, next primes, Mertens tails, and $\sum_{y < p \le q} p^{-2}$ directly from the explicit formula for $\psi_1(t)$ using only Ramanujan's critical-line constant $\tau = \sum_\rho |\rho|^{-2} < 0.047$.
2. **Exact cancellation at CA numbers:** Converting $\log I(N) - \gamma - \log\log\log N$ into Chebyshev's $\psi$-weight via the $\psi$-miracle identity eliminates $\psi - \theta$ corrections and the $\sum_{p > q} \delta_p$ tail over the transition regime, leaving a quadratic concavity penalty balanced by $\sum_{y_2 < p \le q} p^{-2}$.
3. **Bridging $q \in [13, 2\cdot 10^8]$ and $2 \le n \le 5040$ inside Lean's kernel:** Using $10^{12}$-scaled natural-number interval arithmetic and logarithmic-depth divide-and-conquer verification (`runRange`) checked via `decide +kernel` (with zero `native_decide`), every finite regime closes purely inside Lean's trusted kernel, complementing our zero-calculus Regime 3 proof for $q \ge 2\cdot 10^8$.

Following the formalization of RH and Dirichlet GRH by Alpöge [15] and the community edition [16], our separate `RobinLagariasDivisorBounds.Unconditional` module instantiates all 8 conditional main theorems using PaperLib's canonical pillar `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`, discharging Robin's and Lagarias's inequalities unconditionally without importing any upstream Robin pillars or axioms.

---

## 2. Explicit RH-Conditional $\psi_1$, $\psi$, and Mertens Tail Bounds

Throughout, $\Lambda$ denotes the von Mangoldt function, $\psi(x) = \sum_{n \le x} \Lambda(n)$, $\theta(x) = \sum_{p \le x} \log p$, and $\psi_1(t) = \int_0^t \psi(s) ds$. Starting from PaperLib's explicit formula `chebyshev_psi1_explicit_formula`, module `ExplicitPsi1Mertens` avoids all finite zero tables by bounding the zero sum under `RiemannHypothesis` (`tsum_inv_norm_sq_zetaZeroVal_eq_ramanujanTau_of_rh`) via

$$
\sum_{\rho} \frac{1}{|\rho|^2} = \tau < \frac{47}{1000},
$$

together with 12-digit $\mathrm{atanh}(1/3)$ bounds on $\log 2$, $\log(2\pi) < 1.84$, $|(\zeta'/\zeta)(-1)| \le 17$, and PaperLib's trivial-zero bound.

**Theorem 2.1 (Explicit $\psi_1$, $\psi$, and next-prime bounds under RH).** *Assume `RiemannHypothesis`.*

1. *For every $t \ge 2$, $\lvert \psi_1(t) - \frac{1}{2}t^2 \rvert \le E_1(t)$, where*

$$
E_1(t) := \frac{47}{1000} t^{3/2} + \frac{184}{100} t + 18
$$

   *(`abs_psi1_sub_half_sq_le_psi1ErrRH`).*
2. *Differencing $\psi_1$ symmetrically over $[u - h, u + h]$ with $h = 2\sqrt{E_1(u)}$ yields, for all $u \ge 100$, $\lvert \psi(u) - u \rvert \le E_\psi(u)$, where*

$$
E_\psi(u) := 2\sqrt{E_1(u)} + \frac{94}{1000}\sqrt{u} + \frac{184}{100}
$$

   *(`abs_psi_sub_id_le_psiErrRH`).*
3. *For every integer $q \ge 10{,}000$, $q' = \mathrm{nextPrime}(q)$ satisfies $q' \le q + 2.3 E_\psi(q) + 10\sqrt{q}$ (`nextPrime_le_of_rh`).*

Defining the positive antitone weight $w(t) := \frac{\log t + 1}{t^2 (\log t)^2}$ ($t > 1$) and the RH-conditional Stieltjes–Abel tail integral

$$
H_\psi(x) := \int_x^\infty (\psi(t) - t) w(t) dt,
$$

Stieltjes–Abel summation against `TauCeti`'s weighted prime-power sum yields the exact identity (`sum_vonMangoldt_sub_log_log_sub_gamma_eq`) for $x \ge 2$:

$$
\sum_{2 \le n \le \lfloor x \rfloor} \frac{\Lambda(n)}{n\log n} - \log\log x - \gamma = \frac{\psi(x) - x}{x\log x} - H_\psi(x).
$$

Integrating $H_\psi(q)$ by parts once via $\psi_1$ establishes $|H_\psi(q)| \le \mathrm{mertensPsiTailUB}(q)$ (`abs_mertensPsiTail_le_of_rh`) for all $q \ge 2$, where

$$
\mathrm{mertensPsiTailUB}(q) := E_1(q) w(q) + \frac{2 + \frac{3}{\log q} + \frac{2}{(\log q)^2}}{\log q} \left(\frac{0.094}{\sqrt{q}} + \frac{1.84}{q} + \frac{9}{q^2}\right).
$$

Furthermore, monotonicity and convexity of $t \mapsto -\log\log t$ yield the quadratic concavity bound (`concavity_error_le_half`) for all $x, u > 1$:

$$
\frac{u - x}{x\log x} - (\log\log u - \log\log x) \le \frac{1}{2}(u - x)^2 w(\min(x, u)),
$$

and Abel summation over $y < p \le q$ against $c(k) = \mathbf{1}_{\mathrm{Prime}}(k)\log k$ yields the closed-form RH lower bound `abelS2LB y q` ($\le \sum_{y < p \le q} p^{-2}$) for all $100 \le y \le q$ (`abelS2LB_le_sum_Ioc_inv_sq_of_rh`), which is monotone nondecreasing in $q$ on $[y, \infty)$ (`abelS2LB_mono_right`).

---

## 3. Colossally Abundant Numbers and the $\psi$-Miracle Identity

Recall that $N \ge 2$ is colossally abundant (CA) if there exists $\varepsilon > 0$ maximizing $\sigma(n)/n^{1+\varepsilon}$ at $n = N$. Following Alaoglu–Erdős [5] and Nicolas–Robin [9, 11], module `CAStructure` verifies the structural constraints on CA numbers $N \ge 720{,}720$ with largest prime factor $q = p_{\max}(N)$ and $q' = \mathrm{nextPrime}(q)$:

- $13 \le q$ whenever $N \ge 720{,}720$ (`thirteen_le_greatestPrimeFactor_of_ca_ge_720720`);
- every prime $p \le q$ satisfies $v_p(N) \ge \lfloor \log_p q \rfloor$ (`ca_factorization_ge_log`), hence unconditionally $\psi(q) \le \log N$ (`psi_le_log_of_ca`);
- primes $\sqrt{2(q'+1)} < p \le q$ have exponent $v_p(N) = 1$ (`ca_factorization_eq_one_of_gt_sqrt_two`), and primes $(3(q'+1))^{1/3} < p \le q$ have $v_p(N) \le 2$ (`ca_factorization_le_two_of_gt_cbrt_three`).

Under RH, `CAStructure` proves the exact $\psi$-miracle identity (`ca_miracle_identity`):

$$
\log I(N) - \gamma - \log\log\log N = \Bigl(\frac{\log N - q}{q\log q} - (\log\log\log N - \log\log q)\Bigr) - H_\psi(q) + \sum_{p \le q} M_N(p),
$$

where for each prime $p \le q$ with $a_p = v_p(N)$ and $b_p = \lfloor \log_p q \rfloor \le a_p$,

$$
M_N(p) := -\frac{(a_p - b_p)\log p}{q\log q} + \left(-\log\Bigl(1 - \frac{1}{p}\Bigr) - \sum_{k=1}^{b_p} \frac{1}{k p^k} + \log\Bigl(1 - \frac{1}{p^{a_p+1}}\Bigr)\right).
$$

Because $M_N(p) \le 0$ for every prime $p \le q$ (`caMiracleTerm_nonpos`), and for $p \in (y_2^+, q]$ (where $a_p = b_p = 1$ once $y_2^+ \ge \sqrt{2(q'+1)}$) the explicit bound on $-\log(1 - p^{-2}) - (-\log(1 - p^{-1}) - p^{-1})$ (`caMiracleTerm_le_of_eq_one`) gives

$$
M_N(p) \le -\left(\frac{1}{2} - \frac{1}{3(p-1)}\right)\frac{1}{p^2},
$$

combining these estimates yields the unified CA Robin margin criterion (`ca_robinQuotient_lt_exp_gamma_of_margin`): under RH, for any CA $N \ge 720{,}720$ with $q \ge 100{,}000$ and $\sqrt{2(q'+1)} \le Y_2 \le q$, if

$$
\frac{1}{2}(\log N - q)^2 w(\min(q, \log N)) + \mathrm{mertensPsiTailUB}(q) < \left(\frac{1}{2} - \frac{1}{3(Y_2 - 1)}\right) \sum_{Y_2 < p \le q} \frac{1}{p^2},
$$

then $G(N) < e^\gamma$. Complementing this, `ca_log_sub_psi_le_coarse` and `ca_log_sub_psi_le_sharp` provide unconditional upper bounds on $\log N - \psi(q)$ across the $(Y_2, Y_3)$ exponent-cutoff ranges.

---

## 4. Pure-`Nat` Kernel Certificates for Regimes 0–2 and Small-$n$ Lagarias

Rather than checking millions of integers dynamically or appealing to `native_decide`, `CertArith` implements a verified library of $10^{12}$-scaled pure-`Nat` interval operations evaluated directly inside Lean's kernel via `decide +kernel`:

- **Normalized logarithms:** Using $b = \lfloor \log_2(m/d) \rfloor$ to reduce $m / (d\cdot 2^b) \in [1, 2)$, `logFracLb1T` and `logFracUb1T` truncate the $\mathrm{atanh}$ series with rigorous remainder bounds via `Real.sum_range_le_log_div` and `Real.log_div_le_sum_range_add`.
- **Logarithmic-depth range verification:** `runRange f hi d lo st` executes a binary-tree fold of height $d$, preventing $O(n)$ proof-term blowup while preserving invariant soundness (`runRange_sound`).
- **Fast primality, roots, exponentials, and $\sigma(n)$:** Trial division by $\lbrace 2, 3, \dots, 19 \rbrace$ plus verified prime lists below $317$ (`isPrimeFast_iff` up to $100{,}200$) and $460$; integer ceiling roots `ceilSqrt` and `ceilCbrt`; a binary-split $2^b$-power exponential lower bound `expLb1T_le`; and an $O(\sqrt{n})$ divisor sum `sigma1Fast_eq_sigma_one`.

These blocks power four certified regimes (all unconditional except Regime 2's RH margin check):

1. **Regime 0 ($q = 13$, `robinQuotient_lt_exp_gamma_of_regime0`):** An exhaustive pure-`Nat` certificate bounds $v_p(N)$ for $p \in \lbrace 2, 3, 5, 7, 11, 13 \rbrace$ and checks $\log I(N) < \gamma + \log\log\log N$.
2. **Regime 1 ($17 \le q \le 100{,}000$, `robinQuotient_lt_exp_gamma_of_regime1`):** Ten chunks cover $17$ through $100000$. For primes up to $460$, the certificate bounds the exponents block by block. It adds the contributions of larger primes as it scans the range. An upper bound for $\log I(N)$ and a lower bound for $\log N$ certify $\log I(N)<\gamma+\log\log\log N$ without RH.
3. **Regime 2 ($100{,}000 \le q \le 200{,}000{,}000$, `robinQuotient_lt_exp_gamma_of_regime2`):** At each multiple $t$ of $50$ from $50$ to $22000$, the table stores lower and upper bounds for $\theta(t)$ and an upper bound for $\sum_{p\le t}p^{-2}$, all scaled by $10^{12}$. Starting at $A=100000$, the certificate checks the margin on each interval $[A,B]$ and advances to $B$. It takes $B=\lfloor 1.02A\rfloor$ for $A<500000$ and $B=\min(200000000,\lfloor 1.06A\rfloor)$ thereafter. `checkReg2Cert` verifies all intervals in one kernel computation. The proof that these checks imply the Robin bound uses RH.
4. **Small-$n$ Lagarias ($2 \le n \le 5040$, `sigma_lt_lagarias_of_Icc_2_5040`):** `CertLagarias` splits $[2, 5040]$ into five `runRange` chunks, accumulating $10^{12}$-scaled lower bounds on $H_n$ and verifying $\sigma(n) < H_n + e^{H_n}\log H_n$ for every $n \in [2, 5040]$.

---

## 5. Zero-Calculus Regime 3 and Robin's Equivalence

For CA numbers $N \ge 720{,}720$ with $q = p_{\max}(N) \ge 200{,}000{,}000$, `RobinTheorem.lean` resolves the margin inequality asymptotically without differentiation inside the regime proof (`robinQuotient_lt_exp_gamma_of_regime3`). Setting $B_p := 1.01 q$, $Y_2 := 1.43\sqrt{q}$, and $Y_3 := 1.45 q^{1/3}$:

- Combining `ca_log_sub_psi_le_coarse` with $\log\log B_p \le 12.12 q^{1/12}$ and $q^{1/3} \ge 584$ yields $|\log N - q| \le 0.495 q^{3/4}$.
- Elementary algebraic factorizations yield the left-hand upper bound in the margin inequality: $0.131/(\sqrt{q}\log q)$ for the concavity term (`regime3_concav_ub`) plus $0.255/(\sqrt{q}\log q)$ for $\mathrm{mertensPsiTailUB}(q)$ (`regime3_tail_ub`), totalling $< 0.39/(\sqrt{q}\log q)$.
- Evaluating every negative fractional power in `abelS2LB` at $Y_2 = 1.43\sqrt{q}$ and $q \ge 2\cdot 10^8$ bounds the right-hand side below by $0.4999 \cdot 0.874/(\sqrt{q}\log q) > 0.43/(\sqrt{q}\log q)$, closing the margin strictly.

Combining PaperLib's 5,040–55,440 CA reduction with Regimes 0–3 establishes all CA numbers $N > 5040$, and PaperLib's CA characterization transfers the bound to every integer $n > 5040$:

**Theorem 5.1 (Robin's inequality, Ramanujan positivity, and RH equivalences).**

1. (`robin_inequality_of_rh`, `ramanujanT_pos_of_rh`) *Under `RiemannHypothesis`, every integer $n > 5040$ satisfies $\sigma(n) < e^\gamma n \log\log n$ (equivalently $G(n) < e^\gamma$ and $T(n) > 0$).*
2. (`robin_iff_riemannHypothesis`, `robinQuotient_iff_riemannHypothesis`, `ramanujanT_iff_riemannHypothesis`) *Conversely, using PaperLib's oscillation lemma under $\neg\mathrm{RiemannHypothesis}$, each of $\sigma(n) < e^\gamma n \log\log n$ for all $n > 5040$, $G(n) < e^\gamma$ for all $n > 5040$, and $T(n) > 0$ for all $n > 5040$ is equivalent to `RiemannHypothesis`.*
3. (`robin_sharp_at_5040`) *Robin's inequality fails sharply at $n = 5040$, where $e^\gamma \cdot 5040 \cdot \log\log 5040 < \sigma(5040)$ unconditionally.*

---

## 6. Lagarias's Inequality, Oscillation Converse, and Direct Equivalence

Module `LagariasTheorem.lean` derives Lagarias's theorem [12] and its converse from Theorem 5.1 and DeTemple's [10] sharpened harmonic convergence bound $\frac{1}{24(n+1)^2} < H_n - \log(n + \tfrac{1}{2}) - \gamma < \frac{1}{24 n^2}$:

**Theorem 6.1 (Lagarias's inequality and equivalence to RH).**

1. *Forward comparison (`exp_gamma_mul_log_log_lt_lagarias_rhs`):* For every integer $n \ge 3$, $e^\gamma n \log\log n < H_n + e^{H_n}\log H_n$.
2. *Conditional Lagarias bounds (`lagarias_eq_at_one`, `lagarias_strict_of_rh`, `lagarias_inequality_of_rh`):* At $n = 1$, $\sigma(1) = 1 = H_1 + e^{H_1}\log H_1$. Under `RiemannHypothesis`, $\sigma(n) < H_n + e^{H_n}\log H_n$ holds for all $n \ge 2$ (combining `CertLagarias` on $[2, 5040]$ with Theorem 5.1 for $n > 5040$), and $\sigma(n) \le H_n + e^{H_n}\log H_n$ holds for all $n \ge 1$.
3. *Asymptotic upper bound (`lagarias_rhs_le_exp_gamma_mul_one_add`):* Unconditionally for every $n \ge 100$,

$$
H_n + e^{H_n}\log H_n \le e^\gamma n \log\log n \left(1 + \frac{6}{\log n}\right).
$$

4. *Converse oscillation (`exists_lagarias_counterexample_of_not_rh`):* If $\neg\mathrm{RiemannHypothesis}$, Nicolas's $\Omega_+$ oscillation $\mathrm{modifiedMertensRem}(y) > \delta y^{-b}$ ($0 < b < 1/2$, $\delta > 0$) applied to $N = \mathrm{lcm}(1, \dots, \lfloor y \rfloor)$ yields infinitely many integers $N \ge M$ with $G(N) > e^\gamma(1 + 6/\log N)$, strictly violating Lagarias's inequality.
5. *Equivalences (`lagarias_iff_riemannHypothesis`, `lagarias_strict_iff_riemannHypothesis`, `robin_iff_lagarias`):* Both the non-strict ($n \ge 1$) and strict ($n \ge 2$) Lagarias inequalities are equivalent to `RiemannHypothesis`, and directly equivalent to Robin's global inequality ($n > 5040$).

For part (4), $I(N)$ factors as $\exp(\mathrm{mertensLogSum}(y)) \prod_{p \le y} (1 - p^{-\lfloor \log_p y \rfloor - 1})$; splitting the product tail at $k_0 = \lfloor \sqrt{y} \rfloor$ bounds it below by $1 - 3/\sqrt{y}$, while $\psi(y) - \theta(y) \le 2.2\sqrt{y}$ ensures $\log\theta(y)/\log\psi(y) \ge 1 - 1/\sqrt{y}$ and $\delta y^{-b} > 10/\sqrt{y} \gg 6/\log N$ once $y > (10/\delta + 1)^{1/(1/2 - b)}$.

---

## 7. Unconditional Resolution via the 2026 Formal Proof of RH

Following the formalization of the Riemann Hypothesis by Alpöge [15] and the community edition [16], PaperLib registers the canonical megatheorem pillar:

```lean
PaperLib.RiemannZeta.re_eq_half_of_eq_zero : _root_.RiemannHypothesis
```

Module `RobinLagariasDivisorBounds.Unconditional` is the sole module importing `PaperLib.NumberTheory.LSeries.RiemannHypothesis`. Supplying this single term to our conditional core discharges all 8 unconditional theorem suites—Regime 2, Regime 3, CA numbers $N > 5040$, Robin's quotient and inequality for all $n > 5040$, Ramanujan positivity, and both strict ($n \ge 2$) and non-strict ($n \ge 1$) Lagarias inequalities—without modifying any proof in `Core` and without referencing PaperLib's upstream Robin pillars or `robin_divisor_sum_inequality`.

---

## 8. Lean 4 Formalization Architecture and Axiom Audit

The Lean package in `04-robin-lagarias-divisor-bounds/lean` targets toolchain `leanprover/lean4:v4.36.0` (`autoImplicit = false`, `relaxedAutoImplicit = false`, `warn.sorry = true`, `warningAsError = true`), pinned to `FormalPapers` commit `5db6070952aefa02768874818dcfe51087ffacb2`. Running `lake build RobinLagariasDivisorBounds` succeeds with zero errors, zero warnings, and zero `sorry` across all 11,068 Lake build jobs. Exhaustive `#print axioms` auditing across all 148 public declarations in `Core` (68 definitions/abbreviations and 80 theorems) plus all 8 theorems in `Unconditional` (156 audited declarations total) confirms exact axiom boundaries:

| Module / Result | Key Public Declarations | Observed Axioms |
|---|---|---|
| `ExplicitPsi1Mertens` (Sec. 2; 6 defs, 20 thms) | `psi1ErrRH`, `psiErrRH`, `mertensPsiTail`, `mertensPsiTailUB`, `abelS2LB`, `abs_psi1_sub_half_sq_le_psi1ErrRH`, `abs_psi_sub_id_le_psiErrRH`, `nextPrime_le_of_rh`, `sum_vonMangoldt_sub_log_log_sub_gamma_eq`, `abs_mertensPsiTail_le_of_rh`, `concavity_error_le_half`, `abelS2LB_le_sum_Ioc_inv_sq_of_rh`, etc. | `propext`, `Classical.choice`, `Quot.sound` |
| `CAStructure` (Sec. 3; 1 def, 13 thms) | `caMiracleTerm`, `thirteen_le_greatestPrimeFactor_of_ca_ge_720720`, `ca_factorization_ge_log`, `psi_le_log_of_ca`, `ca_miracle_identity`, `caMiracleTerm_nonpos`, `caMiracleTerm_le_of_eq_one`, `ca_robinQuotient_lt_exp_gamma_of_margin`, etc. | `propext`, `Classical.choice`, `Quot.sound` |
| `CertArith` (Sec. 4; 24 defs, 25 thms) | $10^{12}$-scaled pure-`Nat` log/exp/sqrt/cbrt/$\sigma_1$/`runRange` arithmetic and soundness theorems | Subset of `propext`, `Classical.choice`, `Quot.sound` (pure `Nat` defs use no axioms or `propext` only) |
| `CertRegime01`, `CertRegime2`, `CertLagarias` (Sec. 4; 37 defs, 4 thms) | `robinQuotient_lt_exp_gamma_of_regime0`, `robinQuotient_lt_exp_gamma_of_regime1`, `robinQuotient_lt_exp_gamma_of_regime2`, `sigma_lt_lagarias_of_Icc_2_5040`, and all decision helpers | `propext`, `Classical.choice`, `Quot.sound` |
| `RobinTheorem` (Sec. 5, Thm. 5.1; 9 thms) | `robinQuotient_lt_exp_gamma_of_regime3`, `robinQuotient_lt_exp_gamma_of_ca_of_rh`, `robinQuotient_lt_exp_gamma_of_rh`, `robin_inequality_of_rh`, `ramanujanT_pos_of_rh`, `robinQuotient_iff_riemannHypothesis`, `robin_iff_riemannHypothesis`, `ramanujanT_iff_riemannHypothesis`, `robin_sharp_at_5040` | `propext`, `Classical.choice`, `Quot.sound` |
| `LagariasTheorem` (Sec. 6, Thm. 6.1; 9 thms) | `exp_gamma_mul_log_log_lt_lagarias_rhs`, `lagarias_eq_at_one`, `lagarias_strict_of_rh`, `lagarias_inequality_of_rh`, `lagarias_rhs_le_exp_gamma_mul_one_add`, `exists_lagarias_counterexample_of_not_rh`, `lagarias_iff_riemannHypothesis`, `lagarias_strict_iff_riemannHypothesis`, `robin_iff_lagarias` | `propext`, `Classical.choice`, `Quot.sound` |
| `Unconditional` (Sec. 7; 8 thms) | `MathPapers.RobinLagariasDivisorBounds.Unconditional.*` (all 8 unconditional theorems) | `propext`, `Classical.choice`, `Quot.sound`, `PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx✝` |

PaperLib represents RH by a private axiom. The local Lean kernel checks each instantiation using that axiom. It does not replay the external proof of RH. The core results use only standard Lean axioms, with RH explicit wherever required.

### AI-Assistance Disclosure

The Lean 4 formalization, proof engineering, and manuscript drafting were carried out with assistance from AI coding agents under the human author's direction, review, and responsibility. In accordance with arXiv and formal-mathematics community standards, AI systems are not listed as co-authors; mathematical correctness rests on independent machine verification by the Lean 4 kernel (`v4.36.0`) with zero `sorry` and exhaustive `#print axioms` audits.

---

## References

1. B. Riemann, *Ueber die Anzahl der Primzahlen unter einer gegebenen Grösse*, Monatsberichte der Königlichen Preußischen Akademie der Wissenschaften zu Berlin (1859), 671–680.
2. F. Mertens, *Ein Beitrag zur analytischen Zahlentheorie*, J. reine angew. Math. **78** (1874), 46–62.
3. T. H. Grönwall, *Some asymptotic expressions in the theory of numbers*, Trans. Amer. Math. Soc. **14** (1913), 113–122.
4. S. Ramanujan, *Highly composite numbers*, Proc. London Math. Soc. (2) **14** (1915), 347–409.
5. L. Alaoglu and P. Erdős, *On highly composite and similar numbers*, Trans. Amer. Math. Soc. **56** (1944), 448–469.
6. J. B. Rosser and L. Schoenfeld, *Approximate formulas for some functions of prime numbers*, Illinois J. Math. **6** (1962), 64–94.
7. L. Schoenfeld, *Sharper bounds for the Chebyshev functions $\theta(x)$ and $\psi(x)$. II*, Math. Comp. **30** (1976), 337–360.
8. J.-L. Nicolas, *Petites valeurs de la fonction d'Euler*, J. Number Theory **17** (1983), 375–388.
9. G. Robin, *Grandes valeurs de la fonction somme des diviseurs et hypothèse de Riemann*, J. Math. Pures Appl. **63** (1984), 187–213.
10. D. W. DeTemple, *A quicker convergence to Euler's constant*, Amer. Math. Monthly **100** (1993), 468–470.
11. S. Ramanujan, *Highly composite numbers* (annotated by J.-L. Nicolas and G. Robin), Ramanujan J. **1** (1997), 119–153.
12. J. C. Lagarias, *An elementary problem equivalent to the Riemann hypothesis*, Amer. Math. Monthly **109** (2002), 534–543.
13. K. Briggs, *Abundant numbers and the Riemann hypothesis*, Experiment. Math. **15** (2006), 251–256.
14. T. Morrill and D. J. Platt, *Robin's inequality for 20-free integers*, Integers **21** (2021), Paper A28.
15. L. Alpöge (with Claude), *Remark (Formal Lean 4 Proof of the Riemann Hypothesis and Dirichlet GRH)*, November 2026, `https://alpo.ge/remark.pdf`.
16. L. Sernau and `leanprover-community`, *riemann-hypothesis: Community Edition of the Lean 4 Formalization of RH and Dirichlet GRH*, November 2026, `https://github.com/leanprover-community/riemann-hypothesis`.
