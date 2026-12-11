# Sharp Prime-Counting Error Bounds under the Riemann Hypothesis, Six Equivalent Characterizations, and Formal Verification in Lean 4

- **Author:** Peter Hense
- **Date:** 2026-12-11
- **MSC 2020:** 11N05, 11M26 (Primary); 68V20 (Secondary)
- **Keywords:** Riemann hypothesis, prime-counting function, von Koch bound, Schoenfeld bound, Chebyshev functions, logarithmic integral, Lean 4, formal verification
- **Lean 4 Modules:** [`Core.lean`](../lean/VonKochPrimeError/Core.lean), [`Unconditional.lean`](../lean/VonKochPrimeError/Unconditional.lean), [`VonKochPrimeError.lean`](../lean/VonKochPrimeError.lean) (`leanprover/lean4:v4.36.0`)
- **PDF Edition:** [`von-koch-prime-error.pdf`](von-koch-prime-error.pdf) (compiled from [`latex/main.tex`](latex/main.tex) and [`latex/references.bib`](latex/references.bib))

## Abstract

We present a self-contained analytic development and complete machine-checked Lean 4 formalization of the von Koch and Schoenfeld error theory for the Chebyshev functions $\psi(x)$ and $\theta(x)$ and the prime-counting function $\pi(\lfloor x \rfloor)$ relative to both the offset logarithmic integral $\mathrm{Li}(x) = \int_2^x dt / \log t$ and the Cauchy principal-value integral $\mathrm{li}(x)$. Working first strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), we prove exact Abel summation identities and unconditional $\varepsilon$-power transfer theorems between $\psi(x) - x$, $\theta(x) - x$, and $\pi(\lfloor x \rfloor) - \mathrm{Li}(x)$. Next, using a Hann-window smoothed explicit formula for $\psi(x)$ with smoothing parameter $L = 4\pi / \sqrt{x}$ and zero-sum splitting at $\gamma = \sqrt{x}$, we obtain sharp Schoenfeld estimates preserving an explicit secondary saving:

$$
|\psi(x) - x|, \quad |\theta(x) - x| < \frac{\sqrt{x} (\log x)^2}{8\pi} - \frac{1}{8} \sqrt{x} \log x \qquad \text{for all } x \ge e^{400}
$$

under the Riemann Hypothesis (`RiemannHypothesis`), using a purely symbolic cutoff rather than finite computational zero tables. Dividing by $\log x$ converts the secondary term into $-\frac{1}{8}\sqrt{x}$, which strictly dominates the partial-summation integral tail $\le \sqrt{x} / (4\pi)$ with linear margin $\frac{1}{8} - \frac{1}{4\pi} > \frac{1}{24}$, yielding sharp eventual bounds $|\pi(\lfloor x \rfloor) - \mathrm{Li}(x)| < \sqrt{x} \log x / (8\pi)$ and $|\pi(\lfloor x \rfloor) - \mathrm{li}(x)| < \sqrt{x} \log x / (8\pi)$, alongside six complete bidirectional characterizations of `RiemannHypothesis`. Finally, instantiating the core library with PaperLib's canonical pillar for the November 2026 formal proof of the Riemann Hypothesis renders all fourteen conditional consequences unconditional Lean 4 theorems across a verified axiom boundary.

---

## 1. Introduction

In his foundational 1859 memoir [1], Bernhard Riemann connected the oscillatory fluctuation in the distribution of prime numbers to the nontrivial zeros of $\zeta(s)$ and conjectured that every nontrivial zero lies on the critical line $\mathrm{Re}(s) = \frac{1}{2}$ (the Riemann Hypothesis, $\mathrm{RH}$). In 1901, Helge von Koch [2] proved that $\mathrm{RH}$ implies the near-square-root asymptotic error bounds

$$
\psi(x) - x = O\left(\sqrt{x} (\log x)^2\right), \qquad \theta(x) - x = O\left(\sqrt{x} (\log x)^2\right), \qquad \pi(x) - \mathrm{li}(x) = O\left(\sqrt{x} \log x\right).
$$

Building on the computational explicit-formula program of Rosser and Schoenfeld [3], Lowell Schoenfeld [4] determined sharp explicit leading constants—namely $\frac{1}{8\pi}$—showing under $\mathrm{RH}$ that $|\psi(x) - x| < \sqrt{x}(\log x)^2 / (8\pi)$ for $x \ge 73.2$, $|\theta(x) - x| < \sqrt{x}(\log x)^2 / (8\pi)$ for $x \ge 599$, and $|\pi(x) - \mathrm{li}(x)| < \sqrt{x}\log x / (8\pi)$ for $x \ge 2657$, by combining asymptotic explicit-formula estimates with numerical zero verification at modest heights. Textbook treatments appear in Edwards [5], Titchmarsh [6, Ch. XIV], Iwaniec–Kowalski [7], and Montgomery–Vaughan [8, Ch. 13].

In November 2026, Levent Alpöge (working with Claude) released a formal Lean 4 proof of both the classical Riemann Hypothesis for $\zeta(s)$ and the Generalized Riemann Hypothesis (GRH) for Dirichlet $L$-functions [9], which Luke Sernau and the Lean community streamlined and kernel-checked in `leanprover-community/riemann-hypothesis` [10]. As noted in PaperLib [10], the scope of that breakthrough covers $\zeta(s)$ and Dirichlet $L$-functions over $\mathbb{Q}$, and clean formal reuse separates an axiomatically pure conditional library ([`VonKochPrimeError/Core.lean`](../lean/VonKochPrimeError/Core.lean)) from the single imported pillar `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` ([`VonKochPrimeError/Unconditional.lean`](../lean/VonKochPrimeError/Unconditional.lean)).

**Relation to PaperLib and mathematical contributions.**
Prior modules in PaperLib contain two complementary pieces, neither of which completes the Schoenfeld/von Koch picture across all three counting functions:
- `PaperLib.NumberTheory.RiemannHypothesis.VonKoch` proves the four forward asymptotic $O$-bounds under $\mathrm{RH}$ (via Quasi-RH contour estimates) with unspecified leading constants, no $\psi$/$\pi$ equivalences, and no sharp $\frac{1}{8\pi}$ constant.
- `PaperLib.NumberTheory.PrimeCounting.ModifiedMertens.SchoenfeldTheta` proves Schoenfeld's asymptotic inequality $|\theta(x) - x| < \sqrt{x}(\log x)^2/(8\pi)$ for large $x$ and two equivalences with `RiemannHypothesis` formulated purely for $\theta(x)$, without extending the $\frac{1}{8\pi}$ constant to $\psi(x)$ or $\pi(x) - \mathrm{Li}(x)/\mathrm{li}(x)$ and without isolating an explicit secondary saving.

The present work closes all of these gaps in Lean 4:
1. We prove exact unconditional Abel summation identities and $\varepsilon$-power transfer theorems between $\psi$, $\theta$, and $\pi(\lfloor x \rfloor) - \mathrm{Li}(x)$.
2. Using only PaperLib's public Hann-smoothed explicit formula for $\psi(x)$ and symbolic zero-sum estimates, we prove Schoenfeld's sharp constant $\frac{1}{8\pi}$ simultaneously for both $\psi(x)$ and $\theta(x)$ with an *explicit secondary saving* $-\frac{1}{8}\sqrt{x}\log x$ for all $x \ge e^{400}$. Crucially, while Schoenfeld [4] attains low numerical thresholds ($73.2$, $599$, $2657$) using tabulated prime computations and low zeros, choosing the symbolic threshold $x \ge e^{400}$ replaces all external tables by a short pure-Taylor domination inequality ($u^3 \le 48 e^{u/2}$ for $u = \log x \ge 400$), making the entire proof self-contained inside Lean 4.
3. Dividing $|\theta(x) - x| < \sqrt{x}(\log x)^2/(8\pi) - \frac{1}{8}\sqrt{x}\log x$ by $\log x$ exposes $-\frac{1}{8}\sqrt{x}$, which absorbs both the Abel tail integral $\le \sqrt{x}/(4\pi)$ (since $\frac{1}{8} - \frac{1}{4\pi} > \frac{1}{24}$) and the finite lower-endpoint constants, establishing the sharp eventual Schoenfeld bounds $|\pi(\lfloor x \rfloor) - \mathrm{Li}(x)| < \sqrt{x}\log x/(8\pi)$ and $|\pi(\lfloor x \rfloor) - \mathrm{li}(x)| < \sqrt{x}\log x/(8\pi)$.
4. We assemble six complete bidirectional characterizations of `RiemannHypothesis` across $\psi$, $\pi - \mathrm{Li}$, and $\pi - \mathrm{li}$ (both $\varepsilon$-power and sharp $\frac{1}{8\pi}$ forms), and provide 14 unconditional theorem instantiations in `VonKochPrimeError.Unconditional`.

---

## 2. Preliminaries and Definitions

Throughout, $x \in \mathbb{R}$ denotes a real variable and $\pi = 3.14159\dots$ (`Real.pi`) the circle constant.

**Definition 2.1 (Prime-counting and Chebyshev functions).**
In Mathlib:
- $\psi(x) := \sum_{1 \le n \le \lfloor x \rfloor} \Lambda(n)$ (`Chebyshev.psi x`), where $\Lambda$ is the von Mangoldt function (`ArithmeticFunction.vonMangoldt`);
- $\theta(x) := \sum_{p \le \lfloor x \rfloor, \quad p \text{ prime}} \log p$ (`Chebyshev.theta x`);
- $\pi(\lfloor x \rfloor)$ is represented via `Nat.primeCounting` evaluated at `Nat.floor x` (`⌊x⌋₊.primeCounting`), cast to $\mathbb{R}$.

For comparisons with $\pi(\lfloor x \rfloor)$, we work with both standard conventions of the logarithmic integral:
- the *offset logarithmic integral* formalized in TauCeti as `TauCeti.Real.logIntegral x`, satisfying $\mathrm{Li}(2) = 0$ and $\mathrm{Li}'(t) = 1/\log t$ for $t > 1$:

$$
\mathrm{Li}(x) := \int_2^x \frac{dt}{\log t} \qquad (x \ge 2);
$$

- the *Cauchy principal-value logarithmic integral* formalized in PaperLib as `Real.pvLogIntegral x`:

$$
\mathrm{li}(x) := \mathrm{P.V.} \int_0^x \frac{dt}{\log t},
$$

which is related to $\mathrm{Li}(x)$ on $x > 1$ by the exact identity `Real.pvLogIntegral_sub_logIntegral_eq`:

$$
\mathrm{li}(x) - \mathrm{Li}(x) = \mathrm{li}(2).
$$

For $s \in \mathbb{C}$, `_root_.RiemannHypothesis` states that every nontrivial zero $\rho \in \mathbb{C}$ of `riemannZeta` satisfies $\mathrm{Re}(\rho) = \frac{1}{2}$. PaperLib provides `riemannHypothesis_iff_strip`, showing this is equivalent to $\mathrm{Re}(\rho) = \frac{1}{2}$ for all $\rho \in \mathbb{C}$ with $0 < \mathrm{Re}(\rho) < 1$ and $\zeta(\rho) = 0$.

Our quantitative estimates rely on PaperLib's Hann-window explicit formula package (`HannPerronKernel`, `HannExplicitFormula`, and `ZetaZeroSums` under `ExplicitPrimeAbundancy`). For smoothing width $L > 0$, define the normalized $C^1$ Hann kernel $\varphi_L(u) := (1 - \cos(2\pi u / L))/L$ on $[0, L]$ and its Laplace transform $\Phi_L(s) := \int_0^L e^{-su} \varphi_L(u) du$ ($s \in \mathbb{C}$). Whenever $0 < L \le 1$, $x \ge 1$, and $B, B_1$ bound the upper-half-plane zero sum

$$
Z(L, x, T) := \sum_{0 < \gamma \le T} m_\rho x^{\mathrm{Re}(\rho)} \left\lVert \frac{\Phi_L(\rho)}{\rho} \right\rVert
$$

at $(L, x)$ and $(1, 1)$ respectively (with `zetaZeroSum`), PaperLib establishes `hann_explicit_formula_abs_le` and `hann_psi_lower_bound`:

$$
\left| \int_0^L \psi(x e^{-u}) \varphi_L(u) du - \left(x \mathrm{Re} \Phi_L(1) - \mathrm{Re} \frac{\zeta'(0)}{\zeta(0)}\right) \right| \le E_{\mathrm{left}}(L, x) + 2B,
$$

and

$$
x\left(1 - \frac{L}{2}\right) - (135 + 2B_1) - E_{\mathrm{left}}(L, x) - 2B \le \psi(x),
$$

where

$$
E_{\mathrm{left}}(L, x) := x^{-1/2} \left(40 + (\log(4\pi / L + 2) + 28) \log(4\pi / L) + \frac{1}{L}\right)
$$

bounds the $\mathrm{Re}(s) = -\frac{1}{2}$ vertical contour integral, $|\mathrm{Re}(\zeta'(0)/\zeta(0))| \le 135 + 2B_1$ with $B_1 = \frac{1}{2}$ admissible, and $\mathrm{Re} \Phi_L(1) \le 1$.

---

## 3. Unconditional Abel Summation and $\varepsilon$-Power Transfers

**Theorem 3.1 (Integration by parts for $\mathrm{Li}(x) \log x$).**
For every $x \ge 2$,

$$
\mathrm{Li}(x) \log x - \int_2^x \frac{\mathrm{Li}(t)}{t} dt = x - 2.
$$

*Proof.* Since $t \mapsto \mathrm{Li}(t)\log t$ is continuous on $[2, x]$ and differentiable on $(1, \infty)$ with derivative $\frac{1}{\log t} \log t + \mathrm{Li}(t)\frac{1}{t} = 1 + \mathrm{Li}(t)/t$, and $\mathrm{Li}(t)/t$ is continuous on $(1, \infty)$ hence interval-integrable on $[2, x]$, the fundamental theorem of calculus together with $\mathrm{Li}(2) = 0$ gives the identity directly. $\square$

**Theorem 3.2 (Exact Abel summation transfers).**
For every $x \ge 2$:
1. *(Reverse transfer)*

$$
\theta(x) - x = \bigl(\pi(\lfloor x \rfloor) - \mathrm{Li}(x)\bigr) \log x - 2 - \int_2^x \frac{\pi(\lfloor t \rfloor) - \mathrm{Li}(t)}{t} dt;
$$

2. *(Forward transfer)*

$$
\pi(\lfloor x \rfloor) - \mathrm{Li}(x) = \frac{\theta(x) - x}{\log x} + \frac{2}{\log 2} + \int_2^x \frac{\theta(t) - t}{t (\log t)^2} dt.
$$

*Proof.* Combining Theorem 3.1 with Mathlib's `Chebyshev.theta_eq_primeCounting_mul_log_sub_integral` (with interval-integrability of $\pi(\lfloor t \rfloor)/t$ from monotonicity and boundedness on $(2, x]$) gives (1). Subtracting TauCeti's `logIntegral_eq_div_log_sub_add` from Mathlib's `Chebyshev.primeCounting_eq_theta_div_log_add_integral` and using $(\log t)^{-2} = t / (t (\log t)^2)$ on $(2, x]$ gives (2). $\square$

**Theorem 3.3 (Unconditional $\varepsilon$-power transfers).**
1. If for every $\varepsilon > 0$ there exists $C > 0$ such that $|\psi(x) - x| < C x^{1/2 + \varepsilon}$ for all $x > 1$, then for every $\varepsilon > 0$ there exists $C' > 0$ such that $|\theta(x) - x| < C' x^{1/2 + \varepsilon}$ for all $x > 1$.
2. If for every $\varepsilon > 0$ there exists $C > 0$ such that $|\pi(\lfloor x \rfloor) - \mathrm{Li}(x)| \le C x^{1/2 + \varepsilon}$ for all $x \ge 2$, then for every $\varepsilon > 0$ there exists $C' > 0$ such that $|\theta(x) - x| < C' x^{1/2 + \varepsilon}$ for all $x > 1$.

*Proof.* For (1), $\log x \le x^\varepsilon / \varepsilon$ and Chebyshev's $|\psi(x) - \theta(x)| \le 2\sqrt{x}\log x \le (2/\varepsilon)x^{1/2+\varepsilon}$ yield $C' = C + 2/\varepsilon$. For (2), apply the hypothesis at $\varepsilon / 2$ to get constant $C_1$, and set $C' := 2 C_1 / \varepsilon + 2 + 2 C_1 + 3$. On $1 < x < 2$, $\theta(x) = 0$ so $|\theta(x) - x| = x < 2 \le C' x^{1/2+\varepsilon}$. On $x \ge 2$, the three terms of Theorem 3.2(1) satisfy $|(\pi(\lfloor x \rfloor) - \mathrm{Li}(x))\log x| \le (2C_1/\varepsilon) x^{1/2+\varepsilon}$, $2 \le 2 x^{1/2+\varepsilon}$, and

$$
\left| \int_2^x \frac{\pi(\lfloor t \rfloor) - \mathrm{Li}(t)}{t} dt \right| \le C_1 \int_2^x t^{\varepsilon/2 - 1/2} dt = C_1 \frac{x^{1/2+\varepsilon/2} - 2^{1/2+\varepsilon/2}}{1/2 + \varepsilon/2} \le 2 C_1 x^{1/2+\varepsilon}.
$$

Adding the three bounds gives $|\theta(x) - x| \le (2C_1/\varepsilon + 2 + 2C_1)x^{1/2+\varepsilon} < C' x^{1/2+\varepsilon}$. $\square$

---

## 4. Sharp Schoenfeld $1/(8\pi)$ Bounds with Secondary Saving for $\psi$ and $\theta$

**Lemma 4.1 (Combined zero-sum bound under $\mathrm{RH}$).**
Assume `RiemannHypothesis`. Let $x \ge 750000$, $y > 0$, $T \in \mathbb{R}$, and set $c := \sqrt{x}$ and $L := 4\pi / c$. Then $c \ge 866$ and

$$
Z(L, y, T) \le \sqrt{y} \left( \frac{(\log x)^2}{16\pi} - \frac{1}{8} \log x + 9 \right).
$$

*Proof.* Set $T' := \max(c, T)$. Since $\zeta$ has no nontrivial zeros with $0 < \gamma \le 13$ and $\mathrm{RH}$ forces $\mathrm{Re}(\rho) = \frac{1}{2}$ for every nontrivial strip zero, splitting the zero sum at height $c$ and applying PaperLib's Hann-Laplace bounds $\lVert \Phi_L(\rho)/\rho \rVert \le 1/\gamma$ on $(13, c]$ and $\lVert \Phi_L(\rho)/\rho \rVert \le \frac{c^3}{6\pi} \gamma^{-4}$ on $(c, T']$ (using $Lc = 4\pi$) gives

$$
Z(L, y, T) \le \sqrt{y}\left(S_1(13, c) + \frac{c^3}{6\pi} S_4(c, T')\right), \qquad S_p(a, b) := \sum_{a < \gamma \le b} \frac{m_\rho}{\gamma^p}.
$$

Using PaperLib's Abel-summation bounds on $S_1(13, c)$ and $S_4(c, T')$ together with $\log(c/(2\pi)) = \frac{1}{2}\log x - \log(2\pi)$, $\log(2\pi) < 2$, $\log 13 < 2.6$, and $c \ge 866$, we obtain

$$
S_1(13, c) \le \frac{(\log x)^2}{16\pi} - \frac{\log(2\pi)}{4\pi} \log x + 7, \qquad \frac{c^3}{6\pi} S_4(c, T') \le \frac{1}{72\pi^2} \log x + 2.
$$

Because $\frac{\log(2\pi)}{4\pi} \ge \frac{1}{7}$ and $\frac{1}{72\pi^2} \le \frac{1}{648}$, the net linear coefficient satisfies $-\frac{\log(2\pi)}{4\pi} + \frac{1}{72\pi^2} \le -\frac{1}{7} + \frac{1}{648} < -\frac{1}{8}$. $\square$

**Lemma 4.2 (Left vertical-line bound and Taylor domination at $x \ge e^{400}$).**
1. For $750000 \le x \le y$ and $L = 4\pi / \sqrt{x}$, we have $E_{\mathrm{left}}(L, y) \le (\log x)^2 + 28 \log x + 41$.
2. If $u \ge 400$ and $c = e^{u/2}$, then $-\frac{1}{8} c u + 44 c + 2 u^2 + 28 u + 405 < 0$.

*Proof.* For (1), $c := \sqrt{x} \ge 866$ satisfies $c + 2 \le x$, $y^{-1/2} \le c^{-1} \le 1$, and $1/L \le c$, giving the polynomial bound immediately. For (2), $e^{u/2} \ge (u/2)^3 / 3! = u^3 / 48$ gives $u^3 \le 48 c$, whence $2u^2 + 28u + 405 < 25u^2 < u^3 / 8 \le 6c$ and $50c \le \frac{1}{8}cu$ for $u \ge 400$. $\square$

**Theorem 4.3 (Sharp Schoenfeld bounds with secondary saving).**
Assume `RiemannHypothesis`. Then for all $x \ge e^{400}$:

$$
|\psi(x) - x| < \frac{\sqrt{x} (\log x)^2}{8\pi} - \frac{1}{8} \sqrt{x} \log x, \qquad |\theta(x) - x| < \frac{\sqrt{x} (\log x)^2}{8\pi} - \frac{1}{8} \sqrt{x} \log x.
$$

In particular, $|\psi(x) - x| < \sqrt{x} (\log x)^2 / (8\pi)$ and $|\theta(x) - x| < \sqrt{x} (\log x)^2 / (8\pi)$ for all $x \ge e^{400}$.

*Proof.* Since $e^{400} > e^{15.2} > 3.6 \times 10^6 \ge 750000$, set $L := 4\pi / \sqrt{x} \le \frac{1}{2}$ and $Q(x) := (\log x)^2/(16\pi) - \frac{1}{8}\log x + 9 \ge 0$. Applying `hann_psi_lower_bound` with $B = \sqrt{x} Q(x)$ (by Lemma 4.1) and $B_1 = \frac{1}{2}$, along with Lemma 4.2(1) and $x L / 2 \le 7\sqrt{x}$, yields

$$
x - \psi(x) \le \frac{\sqrt{x}(\log x)^2}{8\pi} - \frac{1}{4}\sqrt{x}\log x + 25\sqrt{x} + (\log x)^2 + 28\log x + 177.
$$

For the upper bound, setting $y := x e^L$ uses monotonicity of $\psi$ ($\psi(x) \le \int_0^L \psi(y e^{-u})\varphi_L(u) du$), $y - x \le 2xL \le 26\sqrt{x}$, $\sqrt{y} \le \sqrt{x} + 4\pi$, `hann_explicit_formula_abs_le`, and $-\mathrm{Re}(\zeta'(0)/\zeta(0)) \le 136$ to obtain

$$
\psi(x) - x \le \frac{\sqrt{x}(\log x)^2}{8\pi} - \frac{1}{4}\sqrt{x}\log x + 44\sqrt{x} + 2(\log x)^2 + 28\log x + 405.
$$

Splitting $-\frac{1}{4} = -\frac{1}{8} - \frac{1}{8}$ and applying Lemma 4.2(2) at $u = \log x \ge 400$, $c = \sqrt{x} = e^{u/2}$ yields the saving bound for $|\psi(x) - x|$. Finally, since $0 \le \psi(x) - \theta(x) \le 2.2\sqrt{x}$ for $x \ge 750000$ (`psi_sub_theta_le_two_point_two_sqrt`) and $25 + 2.2 < 44$, the exact same polynomial $+44\sqrt{x} + 2(\log x)^2 + 28\log x + 405$ dominates both $x - \theta(x)$ and $\theta(x) - x$, establishing the saving bound for $|\theta(x) - x|$. $\square$

---

## 5. Sharp Schoenfeld $1/(8\pi)$ Bounds for $\pi(\lfloor x \rfloor) - \mathrm{Li}(x)$ and $\mathrm{li}(x)$

**Theorem 5.1 (Sharp Schoenfeld bounds for $\pi(\lfloor x \rfloor) - \mathrm{Li}(x)$ and $\mathrm{li}(x)$).**
Assume `RiemannHypothesis`. Then:
1. There exists $X_0 > 0$ such that for all $x > X_0$, $|\pi(\lfloor x \rfloor) - \mathrm{Li}(x)| < \sqrt{x} \log x / (8\pi)$.
2. There exists $X_0' > 0$ such that for all $x > X_0'$, $|\pi(\lfloor x \rfloor) - \mathrm{li}(x)| < \sqrt{x} \log x / (8\pi)$.

*Proof.* Fix any constant $E \ge 0$ (taking $E = 0$ for (1) and $E = |\mathrm{li}(2)|$ for (2)). Let $X_c := e^{400}$, $f(t) := (\theta(t) - t)/(t (\log t)^2)$, and

$$
K := \frac{2}{\log 2} + \int_2^{X_c} |f(t)| dt + E \ge 0, \qquad X_0 := \max\bigl(X_c, (24 K + 1)^2\bigr) > 0.
$$

For $x > X_0 \ge X_c$, dividing Theorem 4.3 by $\log x > 0$ gives

$$
\left|\frac{\theta(x) - x}{\log x}\right| < \frac{\sqrt{x} \log x}{8\pi} - \frac{1}{8}\sqrt{x}.
$$

Splitting the integral in Theorem 3.2(2) at $X_c$ and using $|\theta(t) - t| < \sqrt{t}(\log t)^2 / (8\pi)$ on $[X_c, x]$ gives

$$
\left|\int_{X_c}^x f(t) dt\right| \le \frac{1}{8\pi} \int_{X_c}^x t^{-1/2} dt = \frac{1}{4\pi}\left(\sqrt{x} - \sqrt{X_c}\right) \le \frac{\sqrt{x}}{4\pi}.
$$

Since $4\pi > 12$, we have $\frac{\sqrt{x}}{4\pi} - \frac{1}{8}\sqrt{x} < (\frac{1}{12} - \frac{1}{8})\sqrt{x} = -\frac{1}{24}\sqrt{x}$. Because $\sqrt{x} > 24K + 1 > 24K$, adding both bounds gives $|\pi(\lfloor x \rfloor) - \mathrm{Li}(x)| + E < \sqrt{x}\log x / (8\pi) - \frac{1}{24}\sqrt{x} + K < \sqrt{x}\log x / (8\pi)$. For (2), taking $X_0' := \max(X_0, 2)$ lets $\mathrm{li}(x) - \mathrm{Li}(x) = \mathrm{li}(2)$ finish the proof. $\square$

**Corollary 5.2 (Von Koch asymptotic $O$-bounds).**
Assuming `RiemannHypothesis`, as $x \to +\infty$, $\psi(x) - x = O(\sqrt{x}(\log x)^2)$, $\theta(x) - x = O(\sqrt{x}(\log x)^2)$, $\pi(\lfloor x \rfloor) - \mathrm{Li}(x) = O(\sqrt{x}\log x)$, and $\pi(\lfloor x \rfloor) - \mathrm{li}(x) = O(\sqrt{x}\log x)$.

---

## 6. Six Equivalent Characterizations of the Riemann Hypothesis

**Theorem 6.1 (Six equivalent characterizations of `RiemannHypothesis`).**
Each of the following six statements is unconditionally equivalent to `RiemannHypothesis`:
1. For every $\varepsilon > 0$ there exists $C > 0$ such that $|\psi(x) - x| < C x^{1/2+\varepsilon}$ for all $x > 1$.
2. There exists $X_0 > 0$ such that $|\psi(x) - x| < \sqrt{x}(\log x)^2/(8\pi)$ for all $x > X_0$.
3. For every $\varepsilon > 0$ there exists $C > 0$ such that $|\pi(\lfloor x \rfloor) - \mathrm{Li}(x)| \le C x^{1/2+\varepsilon}$ for all $x \ge 2$.
4. There exists $X_0 > 0$ such that $|\pi(\lfloor x \rfloor) - \mathrm{Li}(x)| < \sqrt{x}\log x/(8\pi)$ for all $x > X_0$.
5. For every $\varepsilon > 0$ there exists $C > 0$ such that $|\pi(\lfloor x \rfloor) - \mathrm{li}(x)| \le C x^{1/2+\varepsilon}$ for all $x \ge 2$.
6. There exists $X_0 > 0$ such that $|\pi(\lfloor x \rfloor) - \mathrm{li}(x)| < \sqrt{x}\log x/(8\pi)$ for all $x > X_0$.

*Proof.*
- **(1) & (2):** Under $\mathrm{RH}$, Theorem 4.3 gives (2) with $X_0 = e^{400}$, and combining $|\psi(x) - x| < \sqrt{x}(\log x)^2/(8\pi)$ with $(\log x)^2 \le \frac{4}{\varepsilon^2} x^\varepsilon$ above $X_1 = \max(X_0, 1)$ plus monotonicity boundedness on $(1, X_1]$ yields (1). Conversely, (2) implies (1) by the same inequality, and (1) yields the $\varepsilon$-power bound on $\theta$ via Theorem 3.3(1), hence `RiemannHypothesis` via PaperLib's Mellin-analytic converse theorem (`PaperLib.Chebyshev.riemannHypothesis_iff_forall_abs_theta_sub_lt_rpow`).
- **(3) & (4):** Under $\mathrm{RH}$, von Koch's explicit bound and $\log x \le x^\varepsilon / \varepsilon$ yield (3), while Theorem 5.1(1) yields (4). Conversely, (4) yields (3) via $\log x \le x^\varepsilon / \varepsilon$ above $X_1 = \max(X_0, 2)$ and monotonicity boundedness on $[2, X_1]$, while (3) implies `RiemannHypothesis` via Theorem 3.3(2).
- **(5) & (6):** Under $\mathrm{RH}$, von Koch's bound for $\pi - \mathrm{li}$ gives (5) and Theorem 5.1(2) gives (6). Conversely, applying $\mathrm{li}(x) - \mathrm{Li}(x) = \mathrm{li}(2)$ reduces (5) directly to (3) (adding $|\mathrm{li}(2)|$) and reduces (6) to (3) via $\log x \le x^\varepsilon / \varepsilon$ and boundedness on $[2, \max(X_0, 2)]$. $\square$

---

## 7. Unconditional Resolution via the 2026 Formal Proof of RH

In November 2026, Alpöge [9] released a formal Lean 4 proof of both RH and Dirichlet GRH, verified against multiple independent kernels in `leanprover-community/riemann-hypothesis` [10] under Mathlib's exact type `_root_.RiemannHypothesis` using only `[propext, Classical.choice, Quot.sound]`. Passing PaperLib's canonical registered pillar `PaperLib.RiemannZeta.re_eq_half_of_eq_zero : _root_.RiemannHypothesis` to our conditional results in `VonKochPrimeError.Core` upgrades all fourteen conditional theorems—two saving bounds ($\psi$, $\theta$), four sharp $1/(8\pi)$ bounds ($\psi$, $\theta$, $\pi - \mathrm{Li}$, $\pi - \mathrm{li}$), four $\varepsilon$-power bounds ($\psi$, $\theta$, $\pi - \mathrm{Li}$, $\pi - \mathrm{li}$), and four von Koch `IsBigO` bounds—into unconditional Lean 4 theorems inside `VonKochPrimeError.Unconditional` without modifying any proof in `Core`.

---

## 8. Lean 4 Formalization Architecture and Axiom Audit

Built on `leanprover/lean4:v4.36.0` with `autoImplicit = false`, `relaxedAutoImplicit = false`, `warn.sorry = true`, and `warningAsError = true` (9,242 Lake jobs, zero `sorry`, zero warnings).

| Paper Result | Lean 4 Declaration(s) | Observed `#print axioms` |
|---|---|---|
| Theorem 3.1 | `MathPapers.VonKochPrimeError.logIntegral_mul_log_sub_integral_eq` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 3.2 | `theta_sub_self_eq_primeCounting_sub_logIntegral`, `primeCounting_sub_logIntegral_eq_theta_sub_self` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 3.3 | `exists_abs_theta_sub_lt_rpow_of_psi`, `exists_abs_theta_sub_lt_rpow_of_primeCounting_sub_logIntegral` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 4.3 (cond.) | `abs_psi_sub_self_lt_schoenfeld_with_saving_of_rh`, `abs_theta_sub_self_lt_schoenfeld_with_saving_of_rh`, `abs_psi_sub_self_lt_sqrt_mul_log_sq_div_eight_pi_of_rh`, `abs_theta_sub_self_lt_sqrt_mul_log_sq_div_eight_pi_of_rh` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 5.1 (cond.) | `exists_abs_primeCounting_sub_logIntegral_lt_sqrt_mul_log_div_eight_pi_of_rh`, `exists_abs_primeCounting_sub_pvLogIntegral_lt_sqrt_mul_log_div_eight_pi_of_rh` | `propext`, `Classical.choice`, `Quot.sound` |
| Corollary 5.2 (cond.) | `isBigO_psi_sub_self_of_rh`, `isBigO_theta_sub_self_of_rh`, `isBigO_primeCounting_sub_logIntegral_of_rh`, `isBigO_primeCounting_sub_pvLogIntegral_of_rh` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 6.1 (6 equivs.) | `riemannHypothesis_iff_forall_abs_psi_sub_lt_rpow`, `riemannHypothesis_iff_exists_abs_psi_sub_lt_sqrt_mul_log_sq_div_eight_pi`, `riemannHypothesis_iff_forall_abs_primeCounting_sub_logIntegral_le_rpow`, `riemannHypothesis_iff_exists_abs_primeCounting_sub_logIntegral_lt_sqrt_mul_log_div_eight_pi`, `riemannHypothesis_iff_forall_abs_primeCounting_sub_pvLogIntegral_le_rpow`, `riemannHypothesis_iff_exists_abs_primeCounting_sub_pvLogIntegral_lt_sqrt_mul_log_div_eight_pi` | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional suite | `MathPapers.VonKochPrimeError.Unconditional.*` (14 theorems covering $\psi$, $\theta$, $\pi - \mathrm{Li}$, $\pi - \mathrm{li}$) | `propext`, `Classical.choice`, `Quot.sound`, `PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx✝` |

PaperLib represents RH by a private axiom. The local Lean kernel checks each instantiation using that axiom. It does not replay the external proof of RH. The core results use only standard Lean axioms, with RH explicit wherever required.

### AI-Assistance Disclosure

The Lean 4 formalization, proof engineering, and manuscript drafting were carried out with assistance from AI coding agents under the human author's direction, review, and responsibility. In accordance with arXiv and formal-mathematics community standards, AI systems are not listed as co-authors; mathematical correctness rests on independent machine verification by the Lean 4 kernel (`v4.36.0`) with zero `sorry` and explicit `#print axioms` audits.

---

## References

1. Bernhard Riemann, *Ueber die Anzahl der Primzahlen unter einer gegebenen Grösse*, Monatsberichte der Königlichen Preußischen Akademie der Wissenschaften zu Berlin, November 1859, 671–680.
2. Helge von Koch, *Sur la distribution des nombres premiers*, Acta Mathematica 24 (1901), 159–182, DOI `10.1007/BF02403071`.
3. J. Barkley Rosser and Lowell Schoenfeld, *Approximate formulas for some functions of prime numbers*, Illinois Journal of Mathematics 6(1) (1962), 64–94, DOI `10.1215/ijm/1255631807`.
4. Lowell Schoenfeld, "Sharper bounds for the Chebyshev functions $\theta(x)$ and $\psi(x)$. II," *Mathematics of Computation* 30(134) (1976), 337–360, DOI `10.1090/S0025-5718-1976-0457374-X`.
5. Harold M. Edwards, *Riemann's Zeta Function*, Academic Press, 1974.
6. Edward Charles Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press, 1986.
7. Henryk Iwaniec and Emmanuel Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53, 2004, DOI `10.1090/coll/053`.
8. Hugh L. Montgomery and Robert C. Vaughan, *Multiplicative Number Theory I: Classical Theory*, Cambridge University Press, 2006, DOI `10.1017/cbo9780511618314`.
9. Levent Alpöge (with Claude), *Remark (Formal Lean 4 Proof of the Riemann Hypothesis and Dirichlet GRH)*, November 20, 2026, <https://alpo.ge/remark.pdf>.
10. Luke Sernau and leanprover-community, *riemann-hypothesis: Community Edition of the Lean 4 Formalization of RH and Dirichlet GRH*, November 2026, <https://github.com/leanprover-community/riemann-hypothesis>.
