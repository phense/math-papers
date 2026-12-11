# Cramér Prime Gap Bounds, Short-Interval Primes, and Mean-Square Estimates from the Riemann Hypothesis in Lean 4

**Author:** Peter Hense
**Date:** 2026-12-11
**PDF:** [`cramer-prime-gaps.pdf`](cramer-prime-gaps.pdf) · **LaTeX Source:** [`latex/main.tex`](latex/main.tex)

---

## Abstract

We formalize in Lean 4 (`v4.36.0`) a suite of Cramér-style and Selberg-style prime-gap theorems derived directly from the Riemann Hypothesis (`RH`). Rather than passing through global error bounds $|\psi(x)-x| \ll \sqrt{x}(\log x)^2$ (which yield only $p_{n+1} - p_n \ll \sqrt{p_n}(\log p_n)^2$), we develop from first principles a smoothed **Hann difference explicit formula** for $\psi_L(y) - \psi_L(x)$ in which the Hann transform decays as $O((L|\gamma|)^{-3})$ for $|\gamma|>3\pi/L$. Under `RiemannHypothesis`, a three-band Abel summation analysis of this Hann difference yields:

1. Explicit prime-existence intervals $(x, x + 2\sqrt{x}\log x]$ for every $x \ge 2$ (certified below $e^{14}$ via a 106-prime computational ladder), together with the global prime-gap bound $p_{n+1} - p_n \le 2\sqrt{p_n}\log p_n$ and the sharper asymptotic bound $\frac{8}{5}\sqrt{x}\log x$ for $x \ge e^{20}$;
2. The Schoenfeld short-interval benchmark $\sqrt{x}(\log x)^2/(4\pi)$ for $x \ge e^{21}$, primes between consecutive cubes $x^3 < p < (x+1)^3$ for every real $x \ge 1$ (using a 99-prime ladder below $x = 75$), and primes in $(x^\alpha, (x+1)^\alpha)$ for each $\alpha > 2$ and all sufficiently large $x$;
3. Short-interval prime-number-theorem asymptotics for $\psi$, $\theta$, and $\pi$ for $y \le x$ with $y/(\sqrt{x}\log x) \to \infty$, covering every power interval $(x, x + x^\theta]$ with $\theta \in (1/2, 1]$.

Building further on the Hann difference formula via a continuous Fejér kernel on $\log x$ and a uniform unit-strip zero-count bound, we prove Selberg's mean-square estimate for $\psi_L(x e^\eta) - \psi_L(x)$, derive an explicit measure bound for prime-free short intervals on $[X, 2X]$, deduce Selberg's almost-all prime existence theorem in $(x, x + \varphi(X)(\log X)^2]$ whenever $\varphi(X) \to \infty$, and establish both Selberg's second moment $\sum_{p_n \le X}(p_{n+1}-p_n)^2 \le C X(\log X)^3$ and Cramér's (1921) weighted second moment $\sum_{p_n \le X}(p_{n+1}-p_n)^2 / p_n \le C(\log X)^4$. All conditional core declarations verify strictly under `[propext, Classical.choice, Quot.sound]`, and a separate `Unconditional` module instantiates all 19 conditional main theorems using PaperLib's registered 2026 RH proof pillar.

---

## 1. Introduction

Understanding the size of gaps $g_n := p_{n+1} - p_n$ between consecutive primes and the distribution of primes in short intervals $(x, x + y]$ lies at the center of analytic prime number theory [1, 11]. Inserting von Koch's global RH bound $\psi(x) = x + O(\sqrt{x}(\log x)^2)$ [2, 8] directly into $\psi(x + y) - \psi(x)$ loses a factor of $\log x$, proving only $p_{n+1} - p_n = O(\sqrt{p_n}(\log p_n)^2)$ (for instance $\sqrt{x}(\log x)^2/(4\pi)$). To recover Cramér's sharp $O(\sqrt{x}\log x)$ scale [3, 5] and Selberg's mean-square estimates [7], one must difference the explicit formula *before* taking absolute values.

Our conditional core is split across three focused modules in `CramerPrimeGaps.Core`:

- `CramerPrimeGaps.HannDiff`: construction of the Hann-smoothed Chebyshev function $\psi_L(x)$, the contour-shifted Hann difference explicit formula on $[x_1, x_2]$, and a three-band Abel-summation bound on the zero sum under `RiemannHypothesis`.
- `CramerPrimeGaps.ShortIntervals`: explicit Cramér prime gaps ($C = 2$ globally for $x \ge 2$ and $C = 8/5$ for $x \ge e^{20}$), Schoenfeld's benchmark at $e^{21}$, Ingham–Cramér primes between consecutive cubes [6, 12] for all real $x \ge 1$ and, for each $\alpha > 2$, between consecutive $\alpha$-powers for sufficiently large $x$, and short-interval prime-counting asymptotics for $y \le x$ with $y/(\sqrt{x}\log x) \to \infty$.
- `CramerPrimeGaps.MeanSquare`: Selberg's $L^2$ Hann-difference estimate on $[X, 2X]$ via a continuous Fejér kernel and uniform unit-strip zero sums, exceptional-set measure bounds, almost-all primes in $(x, x + \varphi(X)(\log X)^2]$, and both Selberg's and Cramér's [4] prime-gap second moments.

Following the formal verification of RH and Dirichlet GRH by Alpöge [14] and the community edition [15], our separate `CramerPrimeGaps.Unconditional` module instantiates all 19 RH-conditional theorems using PaperLib's canonical RH pillar without altering any standard-axiom proof in `Core`.

---

## 2. Preliminaries and Notational Conventions

Let $\psi(x) = \sum_{n \le x} \Lambda(n)$ and $\theta(x) = \sum_{p \le x} \log p$ denote Chebyshev's prime-power and prime counting functions, and write $p_n$ ($n \ge 0$, $p_0 = 2$) for the $n$-th prime, with prime gap $g_n = p_{n+1} - p_n$. Throughout, $L \in (0, 1]$ and $\eta > 0$ denote logarithmic smoothing and interval step parameters, and $\rho = \sigma + i\gamma$ ranges over nontrivial zeros of $\zeta(s)$ (zeros of the entire completion $\xi(s)$ counted with analytic multiplicity).

We make frequent use of a uniform upper bound on $\psi(x) - \theta(x)$ verified in `psi_sub_theta_le_const_sqrt`:

$$
0 \le \psi(x) - \theta(x) \le 150\sqrt{x} \qquad (x \ge 1).
$$

For $x \ge 750000$, PaperLib gives the stronger bound $2.2\sqrt{x}$. For $1 \le x < 750000 < 2^{20}$, Mathlib gives

$$
\psi(x)-\theta(x) \le \sqrt{x}\frac{(\log x)^2}{2\log 2}
\le 200(\log 2)\sqrt{x} < 150\sqrt{x}.
$$

Moreover, $t \mapsto \psi(t) - \theta(t)$ is nondecreasing on $\mathbb{R}$ because $\psi(t) - \theta(t)$ sums $\Lambda(n)$ over non-prime $n \le \lfloor t \rfloor$.

---

## 3. The Hann Difference Explicit Formula

For $L > 0$, PaperLib defines the raised-cosine (Hann) kernel $w_L(u) = \frac{1}{L}(1 + \cos(\pi(2u/L - 1)))$ supported on $[0, L]$, with $\int_0^L w_L(u) du = 1$ and holomorphic Laplace transform

$$
\Phi_L(s) := \int_0^L e^{-s u} w_L(u) du = \frac{1 - e^{-sL}}{sL}\cdot\frac{4\pi^2}{4\pi^2 + s^2 L^2}.
$$

At $s=0$ and $s=\pm 2\pi i/L$ the quotient is interpreted by continuity.

In `HannDiff.lean`, we define the smoothed Chebyshev function

$$
\psi_L(x) := \int_0^L \psi(x e^{-u}) w_L(u) du \qquad (x > 0),
$$

which satisfies the monotonicity sandwich

$$
\psi_L(x) \le \psi(x) \le \psi_L(x e^L) \qquad (x > 0, \quad L > 0).
$$

**Theorem 3.1 (Hann difference explicit formula).**
Let $0<L\le 1$ and $1\le x_1\le x_2$. With zeros counted with multiplicity, put

$$
S_L(T)=\sum_{0<\gamma\le T}\frac{|x_2^\rho-x_1^\rho|}{|\rho|}|\Phi_L(\rho)|,
\qquad \gamma=\mathrm{Im}(\rho).
$$

If $S_L(T)\le B$ for every $T\ge 1$, then

$$
|\psi_L(x_2)-\psi_L(x_1)-(x_2-x_1)\mathrm{Re}\Phi_L(1)|
\le E_L(x_1)+E_L(x_2)+2B,
$$

where the bound on the left vertical line is

$$
E_L(t)=t^{-1/2}\left[40+(\log(4\pi/L+2)+28)(\log(4\pi/L)+1)\right].
$$

Subtracting the two contour formulas cancels the residue at the origin. The two vertical integrals contribute at most $E_L(x_1)+E_L(x_2)$, and conjugate zeros account for the factor $2$.

Under RH, integration along the real interval and the triangle inequality give

$$
\frac{|x_2^\rho-x_1^\rho|}{|\rho|}\le
\min\left(\frac{x_2-x_1}{\sqrt{x_1}},\frac{2\sqrt{x_2}}{|\gamma|}\right).
$$

The unit mass of the kernel gives $|\Phi_L(\rho)|\le 1$. Choose $10\le Y_1\le Y_2$ with $Y_2>2\pi/L$. For $\gamma>Y_2$, the closed form gives

$$
|\Phi_L(\rho)|\le \frac{8\pi^2}{L^3 D\gamma^3},
\qquad D=1-\left(\frac{2\pi}{L Y_2}\right)^2>0.
$$

These estimates bound the three parts of $S_L(T)$ uniformly in $T$ (`zetaZeroDiffSum_le_three_bands_of_rh`).

- **Band 1 ($0<\gamma \le Y_1$):** Chord bound + zero-counting bound $N(Y_1) = O(Y_1\log Y_1)$ gives $(x_2 - x_1) x_1^{-1/2} \cdot O(Y_1 \log Y_1)$.
- **Band 2 ($Y_1 < \gamma \le Y_2$):** Triangle bound + Abel summation on $\sum |\gamma|^{-1}$ (`zetaZeroPowSumDiff_one_le`) gives $\sqrt{x_2}\cdot O((\log Y_2)^2 - (\log Y_1)^2 + \log Y_2)$.
- **Band 3 ($Y_2 < \gamma \le T$):** Triangle bound + cubic Hann decay + Abel summation on $\sum |\gamma|^{-4}$ (`zetaZeroPowSumDiff_four_tail_le`) absorbs the high-frequency tail into $\sqrt{x_2}/(L^3 D Y_2^3)\cdot O(\log Y_2)$.

---

## 4. Explicit Cramér Prime Gaps and Short-Interval Asymptotics

### 4.1 Explicit Cramér Intervals with $C = 2$ and $C = 8/5$

**Theorem 4.1 (Explicit and asymptotic Cramér prime gaps).** *Assume `RiemannHypothesis`.*

1. *For every real $x \ge 2$, there exists a prime $p \in (x, x + 2\sqrt{x}\log x]$. Consequently, for every $n \ge 0$,*

   $$
   p_{n+1} - p_n \le 2\sqrt{p_n}\log p_n,
   $$

   *and in particular $p_{n+1} - p_n = O(\sqrt{p_n}\log p_n)$ (instantiating PaperLib's `HasRHPrimeGapBound 2` and `CramerRHPrimeGapBound`).*
2. *For every real $x \ge e^{20}$, there exists a prime $p \in (x, x + \frac{8}{5}\sqrt{x}\log x]$; hence $p_{n+1} - p_n \le \frac{8}{5}\sqrt{p_n}\log p_n$ whenever $p_n \ge e^{20}$.*

*Proof outline.* For the interval $(x,x+C\sqrt{x}\log x]$ we take

$$
L=\frac{C\log x}{3\sqrt{x}},\quad x_1=xe^L,\quad x_2=x+C\sqrt{x}\log x,
\quad Y_1=\frac{2x_1}{x_2-x_1},\quad Y_2=\frac{3\pi}{L}.
$$

Thus $D=5/9$. Both cutoffs have order $\sqrt{x}/\log x$ for fixed $C$, so $\log(Y_2/Y_1)$ stays bounded. Each band contributes $O(\sqrt{x}\log x)$. The shift to $x_1$ ensures $\psi(x)\le\psi_L(x_1)$, while $\psi_L(x_2)\le\psi(x_2)$.

For $x \ge e^{20}$ (so $\sqrt{x} \ge 20{,}589$ and $x \ge 750{,}000$) and for $x \ge e^{14}$ at constant $C = 2$ (so $\sqrt{x} \ge 1{,}046$ and $x \ge 750{,}000$), PaperLib's comparison $\psi(t) - \theta(t) \le 2.2\sqrt{t}$ and the explicit margin check `hannMarginOk` show that the three-band error plus left-line bound stays strictly smaller than the main term $(x_2 - x_1)\mathrm{Re}\Phi_L(1)$. On the compact region $[2, 1{,}220{,}000] \supset [2, e^{14}]$, a **106-prime certified ladder** (`IsCramerLadder`) terminating at $q_{105} = 1{,}220{,}839$ verifies the interval computationally via kernel reflection. Notice that Carneiro–Milinovich–Soundararajan [13] achieved the sharper asymptotic constant $21/25 = 0.84$ by Fourier optimization; Hann smoothing yields the fully explicit constants $C = 8/5$ above $e^{20}$ and $C = 2$ globally on $[2, \infty)$.

### 4.2 Schoenfeld Benchmark, Cubes, $\alpha$-Powers, and Short-Interval Asymptotics

**Theorem 4.2 (Schoenfeld benchmark, cubes, and $\alpha$-powers).** *Assume `RiemannHypothesis`.*

1. *Schoenfeld benchmark (`exists_prime_Ioc_add_schoenfeld_of_rh`):* for every $x \ge e^{21}$, there exists a prime $p \in (x, x + \sqrt{x}(\log x)^2/(4\pi)]$. (A general unconditional direct-differencing criterion `exists_prime_Ioc_of_abs_theta_sub_le` is also formalized.)
2. *Primes between consecutive cubes (`exists_prime_between_cubes_of_rh`):* for every real $x \ge 1$, there exists a prime $p$ satisfying $x^3 < p < (x+1)^3$ (matching Ingham [6] and Dudek [12]).
3. *Primes between consecutive $\alpha$-powers (`exists_prime_between_rpow_of_rh`):* for every real $\alpha > 2$, there exists $X_0 \ge 1$ such that $(x^\alpha, (x+1)^\alpha)$ contains a prime for every $x \ge X_0$.

For part (2), Theorem 4.1(1) covers $x \ge 75$ since $(x+1)^3 - x^3 > 3x^2 > 6 x^{3/2}\log x$, while $[1, 75]$ is covered by a **99-prime cube ladder** reaching $430{,}357 > 75^3$.

**Theorem 4.3 (Short-interval asymptotics under RH).** *Assume `RiemannHypothesis`, and let $\varepsilon > 0$. There exist $A > 0$ and $X_0 \ge 2$ such that for all $x \ge X_0$ and all $y$ with $A\sqrt{x}\log x \le y \le x$:*

$$
|\psi(x+y) - \psi(x) - y| \le \varepsilon y, \qquad |\theta(x+y) - \theta(x) - y| \le \varepsilon y, \qquad \left|\sum_{x < p \le x + y} 1 - \frac{y}{\log x}\right| \le \varepsilon \frac{y}{\log x}.
$$

*In particular, `Nat.IsShortIntervalPrimeAsymptotic` holds at every $\theta \in (1/2, 1]$ (improving Heath-Brown's unconditional $\theta > 7/12$ [10] down to $\theta > 1/2$).*

---

## 5. Selberg Mean-Square Estimates, Measure Bounds, and Second Moments

### 5.1 Continuous Fejér Kernel and Uniform Unit-Strip Zero Sums

In `MeanSquare.lean`, changing variables $x = e^u$ ($u \in [\log X, \log(2X)]$) turns the Hann zero sum into a trigonometric polynomial.

**Lemma 5.1 (Continuous Fejér identity and integral bound).** *Let $S$ be a finite index set with nonnegative weights $w_i \ge 0$, complex amplitudes $a_i \in \mathbb{C}$, real frequencies $\gamma_i \in \mathbb{R}$, and interval $[A, B]$ with $A < B$. Set $R=B-A$ and $K_R(t)=\max(0,1-|t|/R)$. On $[A,B]$ we have $1\le 2K_R(u-(A+B)/2)$. Expanding the square, bounding the Fourier transform of $K_R$ at angular frequency $\omega$ by $5R/(1+(R\omega)^2)$, and applying $2|a_i a_j| \le |a_i|^2 + |a_j|^2$ gives*

$$
\int_A^B \Bigl|\sum_{i \in S} w_i a_i e^{i\gamma_i u}\Bigr|^2 du \le 10(B - A) \sum_{i \in S} w_i |a_i|^2 \sum_{j \in S} \frac{w_j}{1 + \bigl((B - A)(\gamma_i - \gamma_j)\bigr)^2}
$$

*(formalized in `fejer_integral_bound`).*

Bounding the weighted Lorentzian zero sum via `exists_unit_strip_zero_sum_le`, passing from partial zero sums to the contour limit via Fatou's lemma (`lintegral_liminf_le`), and lifting to the Lebesgue integral on $[X, 2X]$ gives:

**Theorem 5.2 (Selberg's Hann-difference $L^2$ bound).** *Assume `RiemannHypothesis`. There exists $C > 0$ such that for all $X \ge 4$ and all $L, \eta \in (0, 1]$ with $\eta \ge \frac{1}{10X}$ and $L \ge \frac{\eta}{20}$,*

$$
\int_X^{2X} \Bigl(\psi_L(x e^\eta) - \psi_L(x) - (x e^\eta - x)\mathrm{Re}\Phi_L(1)\Bigr)^2 dx \le C \eta X^2 \Bigl(\log \frac{2}{\eta}\Bigr)^2.
$$

### 5.2 Measure of Prime-Free Short Intervals and Almost-All Primes

Choosing $L := \frac{1}{4}\log(1+\delta)$, $\eta := \frac{3}{4}\log(1+\delta)$, and $y = x e^L$ for $\delta \in [1/X, 1/4]$, any prime-free interval $(x, x+\delta x]$ satisfies $\theta(x+\delta x) = \theta(x)$ and forces either a large jump in $R(t) = \psi(t) - \theta(t)$ (bounded in $L^1$ by `psi_sub_theta_le_const_sqrt`) or a large pointwise value of the squared Hann difference (bounded by Markov's inequality and Theorem 5.2):

**Theorem 5.3 (Selberg's exceptional-set measure and almost-all prime theorems).** *Assume `RiemannHypothesis`.*

1. *Measure bound (`exists_primeFree_measure_bound_of_rh`):* there exists $C > 0$ such that for every $X \ge 4$ and $\delta \in [1/X, 1/4]$,

   $$
   \mathrm{vol}\bigl\lbrace x \in [X, 2X] : (x, x + \delta x] \cap \mathbb{P} = \emptyset \bigr\rbrace \le \frac{C}{\delta}\Bigl(\log\frac{4}{\delta}\Bigr)^2.
   $$

2. *Almost-all short-interval primes (`exists_almost_all_shortInterval_prime_of_rh`):* for any $\varphi : \mathbb{R} \to \mathbb{R}$ with $\lim_{X \to \infty} \varphi(X) = \infty$,

   $$
   \lim_{X \to \infty} \frac{1}{X}\mathrm{vol}\bigl\lbrace x \in [X, 2X] : (x, x + \varphi(X)(\log X)^2] \cap \mathbb{P} = \emptyset \bigr\rbrace = 0.
   $$

### 5.3 Selberg's and Cramér's Prime-Gap Second Moments

Partitioning primes $p_n \in [Y, 2Y]$ ($Y \ge Y_0 := 2^{28}$) into small gaps $g_n < 8$ and dyadic gap bands $2^j \le g_n < 2^{j+1}$ ($3 \le j \le \lfloor \log_2(Y/8)\rfloor$, using pairwise disjoint intervals of starting points $[p_n, p_n + 2^{j-1})$ for prime-free intervals at scale $\delta = 2^j/(8Y) \in [1/Y, 1/4]$), and summing over dyadic spatial shells $Y_k = Y_0 2^k \le X$ plus $p_n < Y_0$, establishes both classic second-moment bounds:

**Theorem 5.4 (Selberg 1943 and Cramér 1921 second moments under RH).** *Assume `RiemannHypothesis`. There exist constants $C_1, C_2 > 0$ such that for all $X \ge 2$:*

$$
\sum_{p_n \le X} (p_{n+1} - p_n)^2 \le C_1 X (\log X)^3, \qquad \sum_{p_n \le X} \frac{(p_{n+1} - p_n)^2}{p_n} \le C_2 (\log X)^4.
$$

---

## 6. Unconditional Resolution via the 2026 Formal Proof of RH

In November 2026, Alpöge [14] released a formal Lean 4 proof of both RH and Dirichlet GRH, verified against multiple independent kernels in `leanprover-community/riemann-hypothesis` [15] under Mathlib's exact type `_root_.RiemannHypothesis` using only `[propext, Classical.choice, Quot.sound]`. Passing PaperLib's canonical registered pillar `PaperLib.RiemannZeta.re_eq_half_of_eq_zero : _root_.RiemannHypothesis` to our conditional theorems in `CramerPrimeGaps.Core` converts all 19 conditional results—explicit and asymptotic Cramér prime gaps ($C = 2$ and $C = 8/5$), Schoenfeld's benchmark, consecutive cubes and $\alpha$-powers, short-interval asymptotics ($\psi$, $\theta$, $\pi$, and $\theta \in (1/2, 1]$), Selberg's Hann $L^2$ bound, the prime-free measure bound, almost-all short-interval primes, and both prime-gap second moments—into unconditional Lean 4 theorems inside `CramerPrimeGaps.Unconditional` without modifying any proof in `Core`.

---

## 7. Lean 4 Formalization Architecture and Axiom Audit

Built on `leanprover/lean4:v4.36.0` with `autoImplicit = false`, `relaxedAutoImplicit = false`, `warn.sorry = true`, and `warningAsError = true` (10,482 Lake jobs, zero `sorry`, zero warnings).

| Paper Result | Lean 4 Declaration(s) | Observed `#print axioms` |
|---|---|---|
| Theorem 3.1 & 3-band zero sum | `hannPsi`, `hannPsi_le_psi`, `psi_le_hannPsi_mul_exp`, `hann_diff_explicit_formula_abs_le`, `abel_zero_sum_le_diff`, `zetaZeroPowSumDiff_one_le`, `zetaZeroPowSumDiff_four_tail_le`, `zetaZeroDiffSum_le_three_bands_of_rh` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 4.1 (cond.) | `exists_prime_Ioc_add_two_sqrt_log_of_rh`, `primeGap_le_two_sqrt_log_of_rh`, `hasRHPrimeGapBound_two_of_rh`, `cramerRHPrimeGapBound_of_rh`, `isBigO_primeGap_sqrt_mul_log_of_rh`, `exists_prime_Ioc_add_eight_fifths_sqrt_log_of_rh`, `primeGap_le_eight_fifths_sqrt_log_of_rh` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 4.2 (cond.) | `psi_sub_theta_le_const_sqrt`, `exists_prime_Ioc_of_abs_theta_sub_le`, `exists_prime_Ioc_add_schoenfeld_of_rh`, `exists_prime_between_cubes_of_rh`, `exists_prime_between_rpow_of_rh` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 4.3 (cond.) | `exists_shortInterval_psi_asymptotic_of_rh`, `exists_shortInterval_theta_asymptotic_of_rh`, `exists_shortInterval_primeCount_asymptotic_of_rh`, `isShortIntervalPrimeAsymptotic_of_rh` | `propext`, `Classical.choice`, `Quot.sound` |
| Lemma 5.1 & Theorem 5.2 (cond.) | `fejer_integral_bound`, `exists_unit_strip_zero_sum_le`, `exists_hann_diff_l2_bound_of_rh` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 5.3 & Theorem 5.4 (cond.) | `exists_primeFree_measure_bound_of_rh`, `exists_almost_all_shortInterval_prime_of_rh`, `exists_sum_primeGap_sq_le_of_rh`, `exists_sum_primeGap_sq_div_prime_le_of_rh` | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional suite (Section 6) | `MathPapers.CramerPrimeGaps.Unconditional.*` (all 19 theorems) | `propext`, `Classical.choice`, `Quot.sound`, `PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx✝` |

PaperLib represents RH by a private axiom. The local Lean kernel checks each instantiation using that axiom. It does not replay the external proof of RH. The core results use only standard Lean axioms, with RH explicit wherever required.

### AI-Assistance Disclosure

The Lean 4 formalization, proof engineering, and manuscript drafting were carried out with assistance from AI coding agents under the human author's direction, review, and responsibility. In accordance with arXiv and formal-mathematics community standards, AI systems are not listed as co-authors; mathematical correctness rests on independent machine verification by the Lean 4 kernel (`v4.36.0`) with zero `sorry` and explicit `#print axioms` audits.

---

## References

1. Bernhard Riemann, *Ueber die Anzahl der Primzahlen unter einer gegebenen Grösse*, Monatsberichte der Königlichen Preußischen Akademie der Wissenschaften zu Berlin, November 1859, 671–680.
2. Helge von Koch, *Sur la distribution des nombres premiers*, Acta Mathematica 24 (1901), 159–182, DOI `10.1007/BF02403071`.
3. Harald Cramér, *Some theorems concerning prime numbers*, Arkiv för Matematik, Astronomi och Fysik 15(5) (1920), 1–33.
4. Harald Cramér, *On the distribution of primes*, Proceedings of the Cambridge Philosophical Society 20 (1921), 272–280.
5. Harald Cramér, *On the order of magnitude of the difference between consecutive prime numbers*, Acta Arithmetica 2(1) (1936), 23–46, DOI `10.4064/aa-2-1-23-46`.
6. Albert Edward Ingham, *On the difference between consecutive primes*, The Quarterly Journal of Mathematics 8 (1937), 255–266.
7. Atle Selberg, *On the normal density of primes in small intervals, and the difference between consecutive primes*, Archiv for Mathematik og Naturvidenskab 47(6) (1943), 87–105.
8. Lowell Schoenfeld, "Sharper bounds for the Chebyshev functions $\theta(x)$ and $\psi(x)$. II," *Mathematics of Computation* 30(134) (1976), 337–360, DOI `10.1090/S0025-5718-1976-0457374-X`.
9. Edward Charles Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press, 1986.
10. D. R. Heath-Brown, *The number of primes in a short interval*, Journal für die reine und angewandte Mathematik 389 (1988), 22–63, DOI `10.1515/crll.1988.389.22`.
11. Hugh L. Montgomery and Robert C. Vaughan, *Multiplicative Number Theory I: Classical Theory*, Cambridge University Press, 2006, DOI `10.1017/CBO9780511618314`.
12. Adrian W. Dudek, *On the Riemann Hypothesis and the difference between primes*, International Journal of Number Theory 11(3) (2015), 771–778, DOI `10.1142/S1793042115500426`.
13. Emanuel Carneiro, Micah B. Milinovich, and Kannan Soundararajan, *Fourier optimization and prime gaps*, Commentarii Mathematici Helvetici 94(3) (2019), 533–568, DOI `10.4171/CMH/467`.
14. Levent Alpöge (with Claude), *Remark (Formal Lean 4 Proof of the Riemann Hypothesis and Dirichlet GRH)*, November 20, 2026, <https://alpo.ge/remark.pdf>.
15. Luke Sernau and leanprover-community, *riemann-hypothesis: Community Edition of the Lean 4 Formalization of RH and Dirichlet GRH*, November 2026, <https://github.com/leanprover-community/riemann-hypothesis>.
