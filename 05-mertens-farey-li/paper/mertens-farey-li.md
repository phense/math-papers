# The Mertens Function, Farey Discrepancies, and Li's Criterion Equivalent to the Riemann Hypothesis in Lean 4

**Author:** Peter Hense
**Date:** 2026-12-11
**PDF Version:** [mertens-farey-li.pdf](mertens-farey-li.pdf)

---

## Abstract

We present a modular, machine-checked Lean 4 (`v4.36.0`) formalization unifying four classical equivalences and analytic consequences surrounding the Riemann Hypothesis ($\mathrm{RH}$):

1. **Möbius partial sums, convergence abscissa, and squarefree integers** (`MertensBounds`): Littlewood's Mertens bound $M(x) = O_\varepsilon(x^{1/2 + \varepsilon})$, discrete Abel-summation transfers for $R(N) = \sum_{n=1}^N \mu(n)/n$, the exact ordinary convergence abscissa $\sigma_c(\mu) = 1/2$ of $\sum_{n \ge 1} \mu(n)n^{-s}$, the unconditional squarefree bound $\lvert Q(x) - \frac{6}{\pi^2}x \rvert \le 3\sqrt{x}$, and Axer's conditional asymptotic $Q(x) - \frac{6}{\pi^2}x = O_\varepsilon(x^{2/5 + \varepsilon})$.
2. **Discrete and continuous Farey discrepancies** (`FareyFranelLandau`): Franel's exact $L^2$ identity, Landau's $L^1$ lower bound $\lvert M(N) \rvert \le 2\pi \sum_{i=1}^{A_N} \lvert \delta_i \rvert$ ($N \ge 2$), Mikolás's continuous $L^1$ and $L^2$ discrepancy identities and bound $\lvert M(N) \rvert \le 2\pi \int_0^1 \lvert D_N(x) \rvert\,\mathrm{d}x$, the explicit $L^\infty$ failure witness $\lvert D_N(1/(2N)) \rvert \ge N/8$, and all four bidirectional $\mathrm{RH}$ equivalences.
3. **Li's positivity criterion and generating series** (`LiCriterion`): absolute summability of $\lambda_n = \sum_\rho \mathrm{Re}(1 - (1 - 1/\rho)^n)$, exact evaluation $\lambda_1 = 1 + \gamma/2 - \frac{1}{2}\log(4\pi) = \tau_{\mathrm{Ram}}/2 \in (0.0225, 0.0235)$, analytic continuation and power-series expansion of the Keiper–Li generating function, strict positivity $\lambda_n > 0$ under $\mathrm{RH}$ via high zeta zeros, and a self-contained Bombieri–Lagarias simultaneous box-pigeonhole proof that $\liminf_{n \to \infty} \lambda_n = -\infty$ whenever $\mathrm{RH}$ fails.
4. **Twelve-way `TFAE` consolidation and unconditional instantiation** (`Core` and `Unconditional`): proving `riemannHypothesis_tfae` (`List.TFAE` of 12 equivalent conditions) strictly under standard Lean axioms `[propext, Classical.choice, Quot.sound]` (`82` public declarations across `MertensBounds`, `FareyFranelLandau`, `LiCriterion`, and `Core`), and isolating all `14` unconditional main theorems in `Unconditional` via PaperLib's canonical November 2026 formalization of $\mathrm{RH}$.

---

## 1. Introduction

Littlewood (1912) first showed that the Riemann Hypothesis ($\mathrm{RH}$) is equivalent to the asymptotic bound $M(x) := \sum_{n \le x} \mu(n) = O_\varepsilon(x^{1/2+\varepsilon})$. Later works recast this arithmetic cancellation barrier into uniform distribution laws for Farey fractions (Franel 1924, Landau 1924, Mikolás 1949) and positivity inequalities on the Keiper–Li sequence $\lambda_n$ (Keiper 1992, Li 1997, Bombieri–Lagarias 1999).

Building on Littlewood's equivalence in `PaperLib` and following the November 2026 formalization of $\mathrm{RH}$ by Alpöge and its community edition, this paper formalizes the complete network connecting these criteria inside the Lean package `MertensFareyLi` (`5,397` lines across 6 Lean files, `96` public declarations, `warningAsError = true`, `0` `sorry`, `0` `native_decide`).

---

## 2. Möbius Partial Sums, Abscissa of Convergence, and Squarefree Integers

Let $\mu(n)$ be the Möbius function, $M(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n)$ the Mertens function (`PaperLib.ArithmeticFunction.mertens`), and $R(N) = \sum_{n=1}^N \mu(n)/n$ its reciprocal partial sum (`ArithmeticFunction.moebiusRecipPartialSum`). Finite discrete Abel summation identities on $[1, N]$ and $(A, B]$ (`abel_sum_Icc`, `abel_sum_Ioc`) transfer quantitative power bounds between $M(x)$ and $R(N)$.

### Proposition 2.1 (Abel-Summation Transfer)

Let $C \ge 0$ and $\theta \in (0, 1]$.

1. (`abs_moebiusRecipPartialSum_le_of_abs_mertens_le`, `moebiusRecipPartialSum_isBigO_of_rh`): Under $\mathrm{RH}$, for every $\varepsilon > 0$,

$$
R(N) = O_\varepsilon\!\left(N^{-1/2 + \varepsilon}\right) \qquad (N \to \infty).
$$

2. (`abs_mertens_le_of_abs_moebiusRecipPartialSum_le`): Conversely, if $\lvert R(n) \rvert \le C n^{\theta - 1}$ for all integers $n \ge 1$, then for every real $x \ge 1$,

$$
\lvert M(x) \rvert \le C\left(1 + \frac{1}{\theta}\right) x^\theta.
$$

*Proof sketch.* Pairing Littlewood's bound $\lvert M(x) \rvert = O_\eta(x^{1/2 + \eta})$ with the convergent boundary limit $R(M) \to 0$ and `abel_sum_Ioc` over $(N, M]$ bounds $\lvert R(N) \rvert$ by $O_\varepsilon(N^{-1/2 + \varepsilon})$ as $M \to \infty$. Conversely, writing $\mu(n) = n \cdot (\mu(n)/n)$ and applying `abel_sum_Icc` with weight $w(n) = n$ yields $\lvert M(\lfloor x \rfloor) \rvert \le N \lvert R(N) \rvert + \sum_{k=1}^{N-1} \lvert R(k) \rvert \le C(1 + 1/\theta) x^\theta$. $\square$

### Theorem 2.2 (Möbius Abscissa and Convergence)

Unconditionally, $\sigma_c(\mu) \ge 1/2$ (`half_le_abscissaOfConv_moebius`). Moreover, the following are equivalent:

1. $\mathrm{RH}$;
2. $R(N) = O_\varepsilon(N^{-1/2 + \varepsilon})$ for every $\varepsilon > 0$ (`riemannHypothesis_iff_moebiusRecipPartialSum_isBigO`);
3. $\sigma_c(\mu) = 1/2$ (`riemannHypothesis_iff_abscissaOfConv_moebius_eq_half`);
4. $\sum_{n \ge 1} \mu(n) n^{-s}$ converges at every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 1/2$ (`riemannHypothesis_iff_forall_LSeriesConverges_moebius`).

For the squarefree counting function $Q(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n)^2$ (`squarefreeCount`), using $\mu(n)^2 = \sum_{d^2 \mid n} \mu(d)$ gives $Q(x) = \sum_{1 \le d \le \lfloor \sqrt{x} \rfloor} \mu(d)\lfloor x/d^2 \rfloor$ (`squarefreeCount_eq_sum_moebius_floor_div_sq`), whence unconditionally (`abs_squarefreeCount_sub_six_div_pi_sq_le_three_sqrt`):

$$
\left\lvert Q(x) - \frac{6}{\pi^2} x \right\rvert \le 3\sqrt{x} \qquad (x \ge 1).
$$

### Theorem 2.3 (Squarefree Asymptotic under RH)

Assume $\mathrm{RH}$. For every $\varepsilon > 0$ (`squarefreeCount_error_isBigO_two_fifths_of_rh`, `exists_abs_squarefreeCount_sub_le_two_fifths_of_rh`),

$$
Q(x) - \frac{6}{\pi^2} x = O_\varepsilon\!\left(x^{2/5 + \varepsilon}\right) \qquad (x \to \infty),
$$

and there exists $C_\varepsilon > 0$ such that $\lvert Q(x) - \frac{6}{\pi^2}x \rvert \le C_\varepsilon x^{2/5 + \varepsilon}$ for all $x \ge 1$.

*Proof sketch.* Take $\eta=\min(\varepsilon,1/4)$ and $Y=\lfloor x^{2/5}\rfloor$. Under RH, $|M(t)|\le C_\eta t^{1/2+\eta}$ for $t\ge1$. Partial summation gives

$$
\sum_{d>Y}\frac{\mu(d)}{d^2}
=-\frac{M(Y)}{Y^2}+2\int_Y^\infty\frac{M(t)}{t^3}dt
=O_\eta(Y^{-3/2+\eta}).
$$

For $d\le Y$, replacing each floor by its argument costs at most $Y$ in total. Using $\sum_{d\ge1}\mu(d)/d^2=6/\pi^2$ and the tail estimate gives

$$
\sum_{d\le Y}\mu(d)\lfloor x/d^2\rfloor
=\frac{6x}{\pi^2}+O_\eta(Y+xY^{-3/2+\eta})
=\frac{6x}{\pi^2}+O_\eta(x^{2/5+2\eta/5}).
$$

For $d>Y$, count pairs with $md^2\le x$ in the opposite order. Put $K=\lfloor x/(Y+1)^2\rfloor\le x^{1/5}$. Then

$$
\sum_{Y<d\le\sqrt{x}}\mu(d)\lfloor x/d^2\rfloor
=\sum_{1\le m\le K}\left(M(\sqrt{x/m})-M(Y)\right).
$$

Since $\sqrt{x/m}\ge Y+1$, both Mertens terms are bounded in absolute value by $C_\eta(x/m)^{1/4+\eta/2}$. Summing gives $O_\eta(x^{1/4+\eta/2}K^{3/4-\eta/2})=O_\eta(x^{2/5+2\eta/5})$. The claim follows from $2\eta/5\le\varepsilon$. $\square$

---

## 3. Farey Sequences and the Franel–Landau–Mikolás Equivalences

For $N \ge 1$, let $0 = r_0 < r_1 < \dots < r_{A_N} = 1$ enumerate the Farey sequence of order $N$ (`Rat.fareyElem`), with positive-fraction cardinality $A_N = \sum_{n=1}^N \varphi(n)$ (`Rat.fareyCard`). We define the discrete discrepancy $\delta_i := r_i - i/A_N$ (`fareyDelta`), the continuous discrepancy $D_N(x) := \#\lbrace 1 \le i \le A_N : r_i \le x \rbrace - x A_N$ (`Rat.fareyDiscrepancy`), and the four functionals:

$$
\begin{aligned}
L_1^{\mathrm{disc}}(N) &= \sum_{i=1}^{A_N} \lvert \delta_i \rvert && (\text{Lean: } \mathrm{fareyL1Sum}(N)), \\
L_2^{\mathrm{disc}}(N) &= \sum_{i=1}^{A_N} \delta_i^2 && (\text{Lean: } \mathrm{fareyL2Sum}(N)), \\
L_1^{\mathrm{cont}}(N) &= \int_0^1 \lvert D_N(x) \rvert\,\mathrm{d}x && (\text{Lean: } \mathrm{fareyContL1}(N)), \\
L_2^{\mathrm{cont}}(N) &= \int_0^1 D_N(x)^2\,\mathrm{d}x && (\text{Lean: } \mathrm{fareyContL2}(N)).
\end{aligned}
$$

Evaluating the Bernoulli cross-integrals $\int_0^1 (\lbrace ax \rbrace - \frac{1}{2})(\lbrace bx \rbrace - \frac{1}{2})\,\mathrm{d}x = \frac{\gcd(a,b)^2}{12ab}$ for integers $a, b \ge 1$ (`integral_bernoulli1_mul_bernoulli1`) yields both Mikolás's continuous bridge and Franel's exact $L^2$ identity.

### Theorem 3.1 (Franel's $L^2$ Identity and Continuous Bridge)

For every integer $N \ge 1$ (`integral_fareyDiscrepancy`, `fareyContL2_eq_fareyCard_mul_fareyL2Sum_add`, `franel_identity`),

$$
\int_0^1 D_N(x)\,\mathrm{d}x = -\frac{1}{2}, \qquad
\int_0^1 D_N(x)^2\,\mathrm{d}x = A_N \sum_{i=1}^{A_N} \delta_i^2 + \frac{1}{3},
$$

and

$$
A_N \sum_{i=1}^{A_N} \delta_i^2
= \frac{1}{12} \left( \sum_{a=1}^N \sum_{b=1}^N M\!\left(\left\lfloor \frac{N}{a} \right\rfloor\right) M\!\left(\left\lfloor \frac{N}{b} \right\rfloor\right) \frac{\gcd(a,b)^2}{ab} - 1 \right).
$$

Conversely, the Ramanujan-sum identity (`sum_exp_two_pi_I_coprime_div_eq_moebius`) gives $\sum_{k=1}^{A_N} e^{2\pi i r_k} = M(N)$ (`sum_exp_two_pi_I_fareyElem_eq_mertens`). Integrating $D_N(x) e^{2\pi i x}$ by parts (`integral_fareyDiscrepancy_mul_exp`) and comparing exponential sums termwise yields the $L^1$ lower bounds without logarithmic loss.

### Theorem 3.2 (Landau–Mikolás $L^1$ Bounds and $L^\infty$ Failure)

For every integer $N \ge 2$, $\lvert M(N) \rvert \le 2\pi \sum_{i=1}^{A_N} \lvert \delta_i \rvert$ (`abs_mertens_le_two_pi_mul_fareyL1Sum`); and for every $N \ge 1$, $\lvert M(N) \rvert \le 2\pi \int_0^1 \lvert D_N(x) \rvert\,\mathrm{d}x$ (`abs_mertens_le_two_pi_mul_fareyContL1`). By contrast, at $x = 1/(2N)$ (`abs_fareyDiscrepancy_inv_two_mul_ge`),

$$
\left\lvert D_N\!\left(\frac{1}{2N}\right) \right\rvert \ge \frac{N}{8} \qquad (N \ge 1),
$$

so sublinear $L^\infty$ discrepancy bounds fail.

### Theorem 3.3 (Franel–Landau–Mikolás Equivalences)

Each of the following asymptotic statements for every $\varepsilon > 0$ is equivalent to $\mathrm{RH}$:

1. $\sum_{i=1}^{A_N} \delta_i^2 = O_\varepsilon(N^{-1 + \varepsilon})$ (`riemannHypothesis_iff_fareyL2Sum_isBigO`);
2. $\sum_{i=1}^{A_N} \lvert \delta_i \rvert = O_\varepsilon(N^{1/2 + \varepsilon})$ (`riemannHypothesis_iff_fareyL1Sum_isBigO`);
3. $\int_0^1 D_N(x)^2\,\mathrm{d}x = O_\varepsilon(N^{1 + \varepsilon})$ (`riemannHypothesis_iff_fareyContL2_isBigO`);
4. $\int_0^1 \lvert D_N(x) \rvert\,\mathrm{d}x = O_\varepsilon(N^{1/2 + \varepsilon})$ (`riemannHypothesis_iff_fareyContL1_isBigO`).

---

## 4. Li's Criterion and the Keiper–Li Generating Function

For nontrivial zeros $\rho$ indexed with multiplicity by `Complex.ZetaZeroIdx`, define $w(\rho) = 1 - 1/\rho$ (`liZeroTransform`), satisfying $w(1 - \rho) = w(\rho)^{-1}$, $w(\overline{\rho}) = \overline{w(\rho)}$, and (`norm_sq_liZeroTransform`)

$$
\lVert w(\rho) \rVert^2 = 1 + \frac{1 - 2\mathrm{Re}(\rho)}{\lVert \rho \rVert^2} \qquad (\rho \ne 0).
$$

Binomial expansion of $1 - (1 - 1/\rho)^n$ in powers of $-1/\rho$ (`abs_liRealTerm_le`) proves absolute convergence of the $n$-th Li coefficient (`summable_liRealTerm`):

$$
\lambda_n := \sum_{i \in \mathrm{ZetaZeroIdx}} \mathrm{Re}\!\left( 1 - \left(1 - \frac{1}{\rho_i}\right)^n \right)
\qquad (\text{Lean: } \mathrm{liCoeff}\; n).
$$

In particular, $\lambda_0 = 0$, $\lambda_1 = 1 + \gamma/2 - \frac{1}{2}\log(4\pi) = \tau_{\mathrm{Ram}}/2 \in (45/2000, 47/2000)$ (`liCoeff_one_eq`, `liCoeff_one_pos`, `liCoeff_one_gt_bound`, `liCoeff_one_lt_bound`), and symmetric truncations $\lvert \mathrm{Im}(\rho) \rvert \le T$ and $\lVert \rho \rVert \le R$ converge to $\lambda_n$.

### Theorem 4.1 (Keiper–Li Generating Function)

Let $\xi(s)$ denote `TauCeti.LFunctions.zetaEntireCompletion` and set (`liGeneratingFun`)

$$
G(z) := (1 - z)^{-2} \frac{\xi'}{\xi}\!\left((1 - z)^{-1}\right).
$$

There exists $r > 0$ such that on the disk $\lvert z \rvert < r$, $G(z) = \sum_{n=0}^\infty \lambda_{n+1} z^n$ (`hasFPowerSeriesAt_liGeneratingFun`), and consequently for every $n \in \mathbb{N}$ (`liCoeff_succ_eq_iteratedDeriv`),

$$
\lambda_{n+1} = \frac{1}{n!} \left. \frac{\mathrm{d}^n}{\mathrm{d}z^n} G(z) \right\rvert_{z=0}.
$$

*Proof sketch.* Pairing $\rho$ and $1 - \rho$ (`pairLiTerm`) satisfies $\lVert \mathrm{pairLiTerm}(n,i) \rVert \le C R^n \lVert \rho_i \rVert^{-2}$ where $R \ge 2$ is a common upper bound for all $\lVert w(\rho_i) \rVert$. Summing geometric series inside $\lvert z \rvert < 1/(2R)$ and applying Fubini interchange (`Summable.tsum_comm`) matches the Hadamard logarithmic-derivative series for $\xi'/\xi$, and uniqueness of formal multilinear power series yields $\lambda_{n+1} = G^{(n)}(0)/n!$. $\square$

### Theorem 4.2 (Li's Criterion)

1. (`liCoeff_pos_of_rh`): Assume $\mathrm{RH}$. Every zero satisfies $\lVert w(\rho) \rVert = 1$ and contributes $1 - \mathrm{Re}(w(\rho)^n) \ge 0$; picking a zero ordinate $t = \zeta_{\mathrm{pos}}(k) > 2n + 1$ via `Complex.tendsto_zetaZeroPosOrd_atTop` ensures $0 < n \arctan(t/(t^2 - 1/4)) < 1 < \pi$, whence $\mathrm{Re}(w^n) = \cos(n\theta) < 1$ and strictly $\lambda_n > 0$ for every $n \ge 1$.
2. (`exists_liCoeff_lt_of_not_rh`): Assume $\neg \mathrm{RH}$. Taking zeros off the critical line yields $M := \max_i \lVert w(\rho_i) \rVert > 1$ attained on a nonempty finite set $F_{\max}$ separated by a gap $r_2 < M$ from all other zeros. Quantizing the unit-circle factors $u_i = w(\rho_i)/M$ into $8 \times 8$ coordinate boxes (`exists_unitCircle_simultaneous_re_ge_half`) furnishes arbitrarily large $n$ with $\mathrm{Re}(u_i^n) \ge 1/2$ simultaneously for all $i \in F_{\max}$; the resulting negative main term $-\frac{1}{2} \lvert F_{\max} \rvert M^n$ dominates both the finite $O(r_2^n)$ and tail $O(n^2 r_2^n)$ terms, driving $\lambda_n < B$ for any prescribed $B \in \mathbb{R}$.

Consequently, $\mathrm{RH} \iff (\forall n \ge 1,\, \lambda_n \ge 0) \iff (\forall n \ge 1,\, \lambda_n > 0) \iff (\lambda_n)_{n \in \mathbb{N}}$ is bounded below (`riemannHypothesis_iff_forall_liCoeff_nonneg`, `riemannHypothesis_iff_forall_liCoeff_pos`, `riemannHypothesis_iff_bddBelow_liCoeff`).

---

## 5. Twelve-Way Equivalence, Unconditional Instantiation, and Audit

`MathPapers.MertensFareyLi.riemannHypothesis_tfae` in `Core` proves a single twelve-way `List.TFAE` equivalence linking `RiemannHypothesis`, Littlewood's Mertens bound, the reciprocal Möbius partial-sum bound, $\sigma_c(\mu) = 1/2$, convergence of $\sum \mu(n)n^{-s}$ on $\mathrm{Re}(s) > 1/2$, all four discrete and continuous Farey bounds, and Li's nonnegativity, strict positivity, and lower-boundedness criteria.

`MathPapers.MertensFareyLi.Unconditional` is the sole module importing `PaperLib.NumberTheory.LSeries.RiemannHypothesis`, instantiating all fourteen conditional main theorems via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`.

An exhaustive `#print axioms` audit over all `96` public declarations across the five modules with declarations (`5,397` lines total, `warningAsError = true`, `0` `sorry`, `0` `native_decide`) verified the axiom boundary below:

| Module | Lines | Public decls | Verified axiom dependencies |
| --- | ---: | ---: | --- |
| `MertensBounds` | 1,421 | 18 | `[propext, Classical.choice, Quot.sound]` |
| `FareyFranelLandau` | 2,219 | 28 | `[propext, Classical.choice, Quot.sound]` |
| `LiCriterion` | 1,564 | 35 | `[propext, Classical.choice, Quot.sound]` |
| `Core` | 78 | 1 | `[propext, Classical.choice, Quot.sound]` |
| `Unconditional` | 111 | 14 | `[propext, Classical.choice, Quot.sound, PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx✝]` |
| `MertensFareyLi` | 4 | 0 | Root re-export module |
| **Total** | **5,397** | **96** | Zero `sorryAx`, zero `native_decide` |

PaperLib represents RH by a private axiom. The local Lean kernel checks each instantiation using that axiom. It does not replay the external proof of RH. The core results use only standard Lean axioms, with RH explicit wherever required.

---

## References

1. Aleksander Axer, *Über einige Grenzwertsätze*, Sitzungsberichte der mathematisch-naturwissenschaftlichen Klasse der Kaiserlichen Akademie der Wissenschaften zu Wien, Abt. IIa, vol. 120 (1911), 1253–1298.
2. John Edensor Littlewood, *Quelques conséquences de l'hypothèse que la fonction $\zeta(s)$ de Riemann n'a pas de zéros dans le demi-plan $\mathrm{Re}(s) > 1/2$*, Comptes rendus de l'Académie des sciences 154 (1912), 263–266.
3. Jérôme Franel, *Les suites de Farey et le problème des nombres premiers*, Nachrichten von der Gesellschaft der Wissenschaften zu Göttingen, Mathematisch-Physikalische Klasse (1924), 198–201.
4. Edmund Landau, *Bemerkungen zur vorstehenden Abhandlung von Herrn Franel*, Nachrichten von der Gesellschaft der Wissenschaften zu Göttingen, Mathematisch-Physikalische Klasse (1924), 202–206.
5. Miklós Mikolás, *Farey series and their connection with the prime number problem. I*, Acta Scientiarum Mathematicarum (Szeged) 13, no. 2 (1949), 93–117.
6. J. B. Keiper, *Power series expansions of Riemann's $\xi$ function*, Mathematics of Computation 58, no. 198 (1992), 765–773, DOI `10.1090/S0025-5718-1992-1122072-5`.
7. Xian-Jin Li, *The positivity of a sequence of numbers and the Riemann hypothesis*, Journal of Number Theory 65, no. 2 (1997), 325–333, DOI `10.1006/jnth.1997.2137`.
8. Enrico Bombieri and Jeffrey C. Lagarias, *Complements to Li's criterion for the Riemann hypothesis*, Journal of Number Theory 77, no. 2 (1999), 274–287, DOI `10.1006/jnth.1999.2392`.
9. Levent Alpöge (with Claude, Anthropic), *Remark (Formal Lean 4 Proof of the Riemann Hypothesis and Dirichlet GRH)*, November 20, 2026, <https://alpo.ge/remark.pdf>.
10. Luke Sernau and leanprover-community, *riemann-hypothesis: Community Edition of the Lean 4 Formalization of RH and Dirichlet GRH*, November 2026, <https://github.com/leanprover-community/riemann-hypothesis>.

---

**AI-Assistance Disclosure.** The Lean 4 formalization, proof engineering, and manuscript drafting were carried out with assistance from AI coding agents under the human author's direction, review, and responsibility. In accordance with arXiv and formal-mathematics community standards, AI systems are not listed as co-authors; mathematical correctness rests on independent machine verification by the Lean 4 kernel (`v4.36.0`) with zero `sorry` and exhaustive `#print axioms` audits.
