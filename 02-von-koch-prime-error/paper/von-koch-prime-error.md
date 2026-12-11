# Sharp Prime-Counting Error Bounds under the Riemann Hypothesis, Six Equivalent Characterizations, and Formal Verification in Lean 4

- **Author:** Peter Hense
- **Date:** 2026-12-11
- **MSC 2020:** 11N05, 11M26 (Primary); 68V20 (Secondary)
- **Keywords:** Riemann hypothesis, prime-counting function, von Koch bound, Schoenfeld bound, Chebyshev functions, logarithmic integral, Lean 4, formal verification
- **Lean 4 Modules:** [`Core.lean`](../lean/VonKochPrimeError/Core.lean), [`Unconditional.lean`](../lean/VonKochPrimeError/Unconditional.lean), [`VonKochPrimeError.lean`](../lean/VonKochPrimeError.lean) (`leanprover/lean4:v4.36.0`)
- **PDF Edition:** [`von-koch-prime-error.pdf`](von-koch-prime-error.pdf) (compiled from [`latex/main.tex`](latex/main.tex) and [`latex/references.bib`](latex/references.bib))

## Abstract

We formalize in Lean 4 six criteria for the Riemann hypothesis (RH). For each of $\psi(x)-x$, $\pi(\lfloor x\rfloor)-\mathrm{Li}(x)$ and $\pi(\lfloor x\rfloor)-\mathrm{li}(x)$ we give two criteria, one with exponent $1/2+\varepsilon$ and one with coefficient $1/(8\pi)$. We retain a secondary term in the proof of Schoenfeld's bounds. Under RH we obtain

$$
\max\bigl(|\psi(x)-x|,|\theta(x)-x|\bigr)
< \frac{\sqrt{x}(\log x)^2}{8\pi}-\frac18\sqrt{x}\log x
\qquad (x\ge e^{400}).
$$

After division by $\log x$, the saving $\sqrt{x}/8$ exceeds the upper bound $\sqrt{x}/(4\pi)$ from the tail integral in Abel summation. The difference absorbs the fixed endpoint terms. For all sufficiently large $x$, both prime-counting errors are therefore less than $\sqrt{x}\log x/(8\pi)$ in absolute value.

---

## 1. Introduction

Riemann [1] related the distribution of primes to the zeros of $\zeta(s)$ in 1859. His hypothesis (RH) states that every nontrivial zero has real part $1/2$. In 1901 von Koch [2] deduced from RH the error estimates

$$
\psi(x) - x = O\left(\sqrt{x} (\log x)^2\right), \qquad \theta(x) - x = O\left(\sqrt{x} (\log x)^2\right), \qquad \pi(x) - \mathrm{li}(x) = O\left(\sqrt{x} \log x\right).
$$

Rosser and Schoenfeld [3] developed explicit estimates for the prime-counting functions. Under RH, Schoenfeld [4] bounded $|\psi(x)-x|$ and $|\theta(x)-x|$ by $\sqrt{x}(\log x)^2/(8\pi)$ for $x\ge73.2$ and $x\ge599$, respectively. His bound for $|\pi(x)-\mathrm{li}(x)|$ is $\sqrt{x}\log x/(8\pi)$ for $x\ge2657$. For the analytic background see Edwards [5], Titchmarsh [6, Ch. XIV], Iwaniec–Kowalski [7] and Montgomery–Vaughan [8, Ch. 13].

PaperLib's `VonKoch` module gives the asymptotic bounds under RH. Its `SchoenfeldTheta` module proves Schoenfeld's estimate for $\theta$ for sufficiently large $x$ and two criteria for RH in terms of $\theta$. To carry the coefficient $1/(8\pi)$ over to $\pi$, we need an estimate for $\theta$ that also accounts for the integral in Abel summation.

We smooth the explicit formula for $\psi$ with a Hann window of width $L=4\pi/\sqrt{x}$ and split the sum over zeros at height $\sqrt{x}$. Keeping the negative term linear in $\log x$ saves $\sqrt{x}\log x/8$ in the bound for each Chebyshev function. Our threshold $x\ge e^{400}$ is much larger than Schoenfeld's. It allows us to bound the remainder using $u^3\le48e^{u/2}$ for $u=\log x\ge400$ without a table of zeros.

The margin $1/8-1/(4\pi)>1/24$ suffices for both conventions for the logarithmic integral. In the converse direction, the Abel summation identities transfer bounds of order $x^{1/2+\varepsilon}$ back to $\theta$, where PaperLib's Mellin transform argument applies.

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

## 4. Schoenfeld $1/(8\pi)$ Bounds with Secondary Saving for $\psi$ and $\theta$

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

**Lemma 4.2 (Left vertical-line bound).** For $750000 \le x \le y$ and $L = 4\pi / \sqrt{x}$, we have $E_{\mathrm{left}}(L, y) \le (\log x)^2 + 28 \log x + 41$.

*Proof.* The quantity $c := \sqrt{x} \ge 866$ satisfies $c + 2 \le x$, $y^{-1/2} \le c^{-1} \le 1$, and $1/L \le c$. Substitution in the expression for $E_{\mathrm{left}}(L,y)$ gives the bound. $\square$

**Lemma 4.3 (Taylor domination at $x\ge e^{400}$).** If $u \ge 400$ and $c = e^{u/2}$, then $-\frac{1}{8} c u + 44 c + 2 u^2 + 28 u + 405 < 0$.

*Proof.* $e^{u/2} \ge (u/2)^3 / 3! = u^3 / 48$ gives $u^3 \le 48 c$, whence $2u^2 + 28u + 405 < 25u^2 < u^3 / 8 \le 6c$ and $50c \le \frac{1}{8}cu$ for $u \ge 400$. $\square$

**Theorem 4.4 (Schoenfeld bounds with secondary saving).**
Assume `RiemannHypothesis`. Then for all $x \ge e^{400}$:

$$
|\psi(x) - x| < \frac{\sqrt{x} (\log x)^2}{8\pi} - \frac{1}{8} \sqrt{x} \log x, \qquad |\theta(x) - x| < \frac{\sqrt{x} (\log x)^2}{8\pi} - \frac{1}{8} \sqrt{x} \log x.
$$

In particular, $|\psi(x) - x| < \sqrt{x} (\log x)^2 / (8\pi)$ and $|\theta(x) - x| < \sqrt{x} (\log x)^2 / (8\pi)$ for all $x \ge e^{400}$.

*Proof.* Since $e^{400} > e^{15.2} > 3.6 \times 10^6 \ge 750000$, set $L := 4\pi / \sqrt{x} \le \frac{1}{2}$ and $Q(x) := (\log x)^2/(16\pi) - \frac{1}{8}\log x + 9 \ge 0$. Applying `hann_psi_lower_bound` with $B = \sqrt{x} Q(x)$ (by Lemma 4.1) and $B_1 = \frac{1}{2}$, along with Lemma 4.2 and $x L / 2 \le 7\sqrt{x}$, yields

$$
x - \psi(x) \le \frac{\sqrt{x}(\log x)^2}{8\pi} - \frac{1}{4}\sqrt{x}\log x + 25\sqrt{x} + (\log x)^2 + 28\log x + 177.
$$

For the upper bound, setting $y := x e^L$ uses monotonicity of $\psi$ ($\psi(x) \le \int_0^L \psi(y e^{-u})\varphi_L(u) du$), $y - x \le 2xL \le 26\sqrt{x}$, $\sqrt{y} \le \sqrt{x} + 4\pi$, `hann_explicit_formula_abs_le`, and $-\mathrm{Re}(\zeta'(0)/\zeta(0)) \le 136$ to obtain

$$
\psi(x) - x \le \frac{\sqrt{x}(\log x)^2}{8\pi} - \frac{1}{4}\sqrt{x}\log x + 44\sqrt{x} + 2(\log x)^2 + 28\log x + 405.
$$

Splitting $-\frac{1}{4} = -\frac{1}{8} - \frac{1}{8}$ and applying Lemma 4.3 at $u = \log x \ge 400$, $c = \sqrt{x} = e^{u/2}$ yields the saving bound for $|\psi(x) - x|$. Finally, since $0 \le \psi(x) - \theta(x) \le 2.2\sqrt{x}$ for $x \ge 750000$ (`psi_sub_theta_le_two_point_two_sqrt`) and $25 + 2.2 < 44$, the same polynomial $+44\sqrt{x} + 2(\log x)^2 + 28\log x + 405$ dominates both $x - \theta(x)$ and $\theta(x) - x$, establishing the saving bound for $|\theta(x) - x|$. $\square$

---

## 5. Schoenfeld $1/(8\pi)$ Bounds for $\pi(\lfloor x \rfloor) - \mathrm{Li}(x)$ and $\mathrm{li}(x)$

**Theorem 5.1 (Schoenfeld bounds for $\pi(\lfloor x \rfloor) - \mathrm{Li}(x)$ and $\mathrm{li}(x)$).**
Assume `RiemannHypothesis`. Then:
1. There exists $X_0 > 0$ such that for all $x > X_0$, $|\pi(\lfloor x \rfloor) - \mathrm{Li}(x)| < \sqrt{x} \log x / (8\pi)$.
2. There exists $X_0' > 0$ such that for all $x > X_0'$, $|\pi(\lfloor x \rfloor) - \mathrm{li}(x)| < \sqrt{x} \log x / (8\pi)$.

*Proof.* Fix any constant $E \ge 0$ (taking $E = 0$ for (1) and $E = |\mathrm{li}(2)|$ for (2)). Let $X_c := e^{400}$, $f(t) := (\theta(t) - t)/(t (\log t)^2)$, and

$$
K := \frac{2}{\log 2} + \int_2^{X_c} |f(t)| dt + E \ge 0, \qquad X_0 := \max\bigl(X_c, (24 K + 1)^2\bigr) > 0.
$$

For $x > X_0 \ge X_c$, dividing Theorem 4.4 by $\log x > 0$ gives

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

## 6. Six criteria for the Riemann hypothesis

**Theorem 6.1 (Six criteria for `RiemannHypothesis`).**
Each of the following six statements is unconditionally equivalent to `RiemannHypothesis`:
1. For every $\varepsilon > 0$ there exists $C > 0$ such that $|\psi(x) - x| < C x^{1/2+\varepsilon}$ for all $x > 1$.
2. There exists $X_0 > 0$ such that $|\psi(x) - x| < \sqrt{x}(\log x)^2/(8\pi)$ for all $x > X_0$.
3. For every $\varepsilon > 0$ there exists $C > 0$ such that $|\pi(\lfloor x \rfloor) - \mathrm{Li}(x)| \le C x^{1/2+\varepsilon}$ for all $x \ge 2$.
4. There exists $X_0 > 0$ such that $|\pi(\lfloor x \rfloor) - \mathrm{Li}(x)| < \sqrt{x}\log x/(8\pi)$ for all $x > X_0$.
5. For every $\varepsilon > 0$ there exists $C > 0$ such that $|\pi(\lfloor x \rfloor) - \mathrm{li}(x)| \le C x^{1/2+\varepsilon}$ for all $x \ge 2$.
6. There exists $X_0 > 0$ such that $|\pi(\lfloor x \rfloor) - \mathrm{li}(x)| < \sqrt{x}\log x/(8\pi)$ for all $x > X_0$.

*Proof.*
- **(1) & (2):** Under $\mathrm{RH}$, Theorem 4.4 gives (2) with $X_0 = e^{400}$, and combining $|\psi(x) - x| < \sqrt{x}(\log x)^2/(8\pi)$ with $(\log x)^2 \le \frac{4}{\varepsilon^2} x^\varepsilon$ above $X_1 = \max(X_0, 1)$ plus monotonicity boundedness on $(1, X_1]$ yields (1). Conversely, (2) implies (1) by the same inequality, and (1) yields the $\varepsilon$-power bound on $\theta$ via Theorem 3.3(1), hence `RiemannHypothesis` via PaperLib's Mellin-analytic converse theorem (`PaperLib.Chebyshev.riemannHypothesis_iff_forall_abs_theta_sub_lt_rpow`).
- **(3) & (4):** Under $\mathrm{RH}$, von Koch's explicit bound and $\log x \le x^\varepsilon / \varepsilon$ yield (3), while Theorem 5.1(1) yields (4). Conversely, (4) yields (3) via $\log x \le x^\varepsilon / \varepsilon$ above $X_1 = \max(X_0, 2)$ and monotonicity boundedness on $[2, X_1]$, while (3) implies `RiemannHypothesis` via Theorem 3.3(2).
- **(5) & (6):** Under $\mathrm{RH}$, von Koch's bound for $\pi - \mathrm{li}$ gives (5) and Theorem 5.1(2) gives (6). Conversely, applying $\mathrm{li}(x) - \mathrm{Li}(x) = \mathrm{li}(2)$ reduces (5) directly to (3) (adding $|\mathrm{li}(2)|$) and reduces (6) to (3) via $\log x \le x^\varepsilon / \varepsilon$ and boundedness on $[2, \max(X_0, 2)]$. $\square$

---

## 7. Dependence on the Riemann hypothesis

The Abel summation identities and the six equivalences in Theorem 6.1 use only the standard axioms of Lean. In `VonKochPrimeError.Core` the forward estimates take RH as a hypothesis. The module `VonKochPrimeError.Unconditional` supplies `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` in fourteen proofs. Two retain the secondary term for $\psi$ and $\theta$. For each of the four errors we also obtain a bound with coefficient $1/(8\pi)$, an $\varepsilon$-power bound and a von Koch estimate.

PaperLib represents RH by a private axiom. The kernel checks these corollaries relative to that axiom. The build does not replay the proof announced by Alpöge [9] or its community edition [10].

---

## 8. Lean formalization and axiom audit

Built on `leanprover/lean4:v4.36.0` with `autoImplicit = false`, `relaxedAutoImplicit = false`, `warn.sorry = true`, and `warningAsError = true` (9,242 Lake jobs, zero `sorry`, zero warnings).

| Paper Result | Lean 4 Declaration(s) | Observed `#print axioms` |
|---|---|---|
| Theorem 3.1 | `MathPapers.VonKochPrimeError.logIntegral_mul_log_sub_integral_eq` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 3.2 | `theta_sub_self_eq_primeCounting_sub_logIntegral`, `primeCounting_sub_logIntegral_eq_theta_sub_self` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 3.3 | `exists_abs_theta_sub_lt_rpow_of_psi`, `exists_abs_theta_sub_lt_rpow_of_primeCounting_sub_logIntegral` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 4.4 (cond.) | `abs_psi_sub_self_lt_schoenfeld_with_saving_of_rh`, `abs_theta_sub_self_lt_schoenfeld_with_saving_of_rh`, `abs_psi_sub_self_lt_sqrt_mul_log_sq_div_eight_pi_of_rh`, `abs_theta_sub_self_lt_sqrt_mul_log_sq_div_eight_pi_of_rh` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 5.1 (cond.) | `exists_abs_primeCounting_sub_logIntegral_lt_sqrt_mul_log_div_eight_pi_of_rh`, `exists_abs_primeCounting_sub_pvLogIntegral_lt_sqrt_mul_log_div_eight_pi_of_rh` | `propext`, `Classical.choice`, `Quot.sound` |
| Corollary 5.2 (cond.) | `isBigO_psi_sub_self_of_rh`, `isBigO_theta_sub_self_of_rh`, `isBigO_primeCounting_sub_logIntegral_of_rh`, `isBigO_primeCounting_sub_pvLogIntegral_of_rh` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 6.1 (6 equivs.) | `riemannHypothesis_iff_forall_abs_psi_sub_lt_rpow`, `riemannHypothesis_iff_exists_abs_psi_sub_lt_sqrt_mul_log_sq_div_eight_pi`, `riemannHypothesis_iff_forall_abs_primeCounting_sub_logIntegral_le_rpow`, `riemannHypothesis_iff_exists_abs_primeCounting_sub_logIntegral_lt_sqrt_mul_log_div_eight_pi`, `riemannHypothesis_iff_forall_abs_primeCounting_sub_pvLogIntegral_le_rpow`, `riemannHypothesis_iff_exists_abs_primeCounting_sub_pvLogIntegral_lt_sqrt_mul_log_div_eight_pi` | `propext`, `Classical.choice`, `Quot.sound` |
| Corollaries using RH | `MathPapers.VonKochPrimeError.Unconditional.*` (14 theorems covering $\psi$, $\theta$, $\pi - \mathrm{Li}$, $\pi - \mathrm{li}$) | `propext`, `Classical.choice`, `Quot.sound`, `PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx✝` |

### AI-Assistance Disclosure

Peter Hense is the sole author and takes responsibility for the mathematics, formalization and exposition. AI coding agents assisted with the proofs and manuscript. The Lean 4 kernel (`v4.36.0`) independently checked the proofs, and `#print axioms` identified the assumptions of each audited declaration.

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
