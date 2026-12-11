# The Lindelöf Hypothesis, Exact Growth Exponents of $\zeta(s)$ and $1/\zeta(s)$, and Formal Verification in Lean 4

- **Author:** Peter Hense
- **Date:** 2026-12-10
- **MSC 2020:** 11M06, 11M26 (Primary); 68V20 (Secondary)
- **Keywords:** Lindelöf hypothesis, Riemann zeta function, Lindelöf $\mu$-function, Phragmén–Lindelöf principle, Lean 4, formal verification
- **Lean 4 Modules:** [`Core.lean`](../lean/LindelofHypothesis/Core.lean), [`Unconditional.lean`](../lean/LindelofHypothesis/Unconditional.lean), [`LindelofHypothesis.lean`](../lean/LindelofHypothesis.lean) (`leanprover/lean4:v4.36.0`)
- **PDF Edition:** [`lindelof-hypothesis.pdf`](lindelof-hypothesis.pdf) (compiled from [`latex/main.tex`](latex/main.tex) and [`latex/references.bib`](latex/references.bib))

## Abstract

We prove in Lean 4 that the vertical growth exponent of the Riemann zeta function satisfies $\mu_\zeta(\sigma)\ge \max(0,1/2-\sigma)$ for every real $\sigma$. Interpolation on a vertical strip rules out negative exponents because $|\zeta(\sigma+it)|\ge1/4$ for $\sigma\ge2$. The functional equation gives the stronger lower bound to the left of the critical line. Equality at every $\sigma$ is equivalent to the Lindelöf hypothesis, as is the single condition $\mu_\zeta(1/2)=0$. Under the Riemann hypothesis, Littlewood's theorem gives equality. We also deduce uniform bounds for all derivatives of $\zeta$ on compact ranges of real parts, the exponent $\mu_{1/\zeta}(\sigma)=0$ for $\sigma>1/2$, and estimates for Hardy's $Z$-function, even moments and the logarithmic derivative.

---

## 1. Introduction

In his 1908 memoir, Ernst Lindelöf [2] introduced the growth exponent $\mu_\zeta(\sigma)$ measuring the vertical polynomial growth of Riemann's zeta function $\zeta(\sigma + it)$ as $|t| \to \infty$, proved convexity of $\mu_\zeta$, and formulated what is now known as the **Lindelöf hypothesis** (LH): for every $\varepsilon > 0$,

$$
\zeta\left(\tfrac12 + it\right) = O_\varepsilon(t^\varepsilon) \qquad (t \to +\infty),
$$

or equivalently $\mu_\zeta(1/2)=0$. Littlewood [3] announced that the Riemann hypothesis (RH) [1] implies LH. Hardy and Littlewood [4] developed the argument and studied the subpolynomial growth of $1/\zeta(s)$ to the right of the critical line. For accounts of this theory see Edwards [5], Titchmarsh [6, Ch. V and Ch. XIV], Patterson [7], Iwaniec–Kowalski [8] and Montgomery–Vaughan [9].

Under RH, PaperLib's version of Littlewood's theorem gives $\mu_\zeta(\sigma)\le\max(0,1/2-\sigma)$. The reverse inequality holds without RH. If the exponent were negative on any vertical line, Phragmén–Lindelöf interpolation would give a negative exponent on a line with $\sigma\ge2$. This contradicts the lower bound $|\zeta(\sigma+it)|\ge1/4$. For $\sigma<1/2$, a lower bound for the factor in the functional equation gives $\mu_\zeta(\sigma)\ge 1/2-\sigma$ by reflection across the critical line.

The lower bound in Theorem 3.3 and the equivalences in Theorem 4.1 use only the standard axioms of Lean. In `LindelofHypothesis.Core`, the evaluation of the exponent and the bounds for derivatives and the reciprocal take RH as a hypothesis.

---

## 2. Preliminaries and Definitions

Throughout, $s = \sigma + it \in \mathbb{C}$ with $\sigma, t \in \mathbb{R}$, and $\zeta(s)$ denotes the meromorphically continued Riemann zeta function (`riemannZeta` in Mathlib), which is holomorphic on $\mathbb{C} \setminus \lbrace 1 \rbrace$ and satisfies the functional equation

$$
\zeta(1 - s) = \chi(s) \zeta(s), \qquad \chi(s) := 2 (2\pi)^{-s} \Gamma(s) \cos\left(\frac{\pi s}{2}\right),
$$

for all $s \in \mathbb{C} \setminus (\lbrace 1 \rbrace \cup \lbrace 0, -1, -2, \dots \rbrace)$, as well as conjugation symmetry $\zeta(\bar{s}) = \overline{\zeta(s)}$ (`riemannZeta_conj`).

**Definition 2.1 (Vertical-line order and Lindelöf $\mu$-function).**
A function $f : \mathbb{C} \to \mathbb{C}$ has *vertical-line growth order at most* $k \in \mathbb{R}$ along $\mathrm{Re}(s) = \sigma$ (formalized as `Lindelof.HasVerticalLineOrder f σ k`) if there exist constants $C > 0$ and $T_0 \ge 1$ such that

$$
\lVert f(\sigma + it) \rVert \le C |t|^k \qquad \text{for all } t \in \mathbb{R} \text{ with } |t| \ge T_0.
$$

The *Lindelöf growth exponent* of $f$ at $\sigma \in \mathbb{R}$ is

$$
\mu_f(\sigma) := \inf\lbrace k \ge 0 : f \text{ has vertical-line order at most } k \text{ at } \sigma \rbrace
$$

(`Lindelof.lindelofMu f σ`).

**Definition 2.2 (Lindelöf hypothesis and Hardy's $Z$-function).**
For $\sigma \in \mathbb{R}$, `LindelofHypothesisOn σ` asserts that $\zeta(\sigma + it) = O(t^\varepsilon)$ as $t \to +\infty$ for every $\varepsilon > 0$. The classical *Lindelöf hypothesis* (`LindelofHypothesis`) is the critical-line case $\zeta(\tfrac12 + it) = O(t^\varepsilon)$ as $t \to +\infty$ for every $\varepsilon > 0$. Hardy's $Z$-function (`hardyZ` in Mathlib) is a real-valued smooth function of $t \in \mathbb{R}$ satisfying $|Z(t)| = |\zeta(\tfrac12 + it)|$ for all $t \in \mathbb{R}$.

We use the following estimates from PaperLib.
- **Phragmén–Lindelöf vertical-strip interpolation** (`Lindelof.exists_uniform_strip_bound_of_boundary_orders`): if $f$ is holomorphic on $\lbrace z \in \mathbb{C} : \sigma_1 < \mathrm{Re}(z) < \sigma_2,\quad |\mathrm{Im}(z)| > T_p \rbrace$, continuous on its closure, satisfies $f(w) = O(\exp(B \lVert w \rVert^A))$ on the strip, and has vertical-line orders $k_1$ at $\sigma_1$ and $k_2$ at $\sigma_2$, then for every $\sigma \in [\sigma_1, \sigma_2]$ the function $f$ has vertical-line order $\frac{(\sigma_2 - \sigma)k_1 + (\sigma - \sigma_1)k_2}{\sigma_2 - \sigma_1}$ uniformly in $\sigma \in [\sigma_1, \sigma_2]$.
- **Quantitative strip & Stirling bounds**: polynomial strip growth `RiemannZeta.exists_norm_riemannZeta_le_on_strip`, Stirling bounds `RiemannZeta.exists_stirling_bounds_on_strip`, and the right half-plane bounds $|\zeta(\sigma + it)| \le 1 + \frac{1}{\sigma - 1}$ ($\sigma > 1$) and $|\zeta(\sigma + it)| \ge \frac{1}{4}$ ($\sigma \ge 2$).

---

## 3. Unconditional Lower Bounds for $\chi(s)$ and $\mu_\zeta(\sigma)$

**Theorem 3.1 (Unconditional lower bound for $\chi(s)$).**
Let $B \ge \tfrac12$. Then there exists a constant $c > 0$ (depending only on $B$) such that for all $s = \sigma + it \in \mathbb{C}$ with $\tfrac12 \le \sigma \le B$ and $|t| \ge 1$,

$$
|\chi(s)| \ge c (1 + |t|)^{\sigma - 1/2}.
$$

*Proof.* By Stirling's estimate on the strip $\tfrac14 \le \mathrm{Re}(s) \le B$, there exists $c_1 > 0$ depending only on $B$ such that

$$
|\Gamma(\sigma + it)| \ge c_1 (1 + |t|)^{\sigma - 1/2} e^{-\pi|t|/2}.
$$

Since $2\pi > 1$ and $\sigma \le B$, we have $|(2\pi)^{-s}| = (2\pi)^{-\sigma} \ge (2\pi)^{-B}$. Expanding $\cos(\pi s/2) = \tfrac12(e^{i\pi s/2} + e^{-i\pi s/2})$ where the two exponentials have moduli $e^{-\pi t/2}$ and $e^{\pi t/2}$, the reverse triangle inequality (handling $t \ge 0$ and $t \le 0$ separately) gives

$$
\left|\cos\left(\frac{\pi s}{2}\right)\right| \ge \frac12\left(e^{\pi |t|/2} - e^{-\pi |t|/2}\right).
$$

Because $|t| \ge 1$ and $\pi > 2$, we have $\pi |t| \ge 1$ and hence $e^{\pi |t|} \ge e \ge 2$, so $e^{-\pi |t|/2} \le \tfrac12 e^{\pi |t|/2}$ and therefore $|\cos(\pi s/2)| \ge \tfrac14 e^{\pi |t|/2}$. Multiplying all four factors in $\chi(s)$, the factors $e^{-\pi|t|/2}$ and $e^{\pi|t|/2}$ cancel identically, leaving $|\chi(s)| \ge c (1 + |t|)^{\sigma - 1/2}$ with $c := (2\pi)^{-B} c_1 / 2 > 0$. $\square$

**Lemma 3.2 (Unconditional non-decay of $\zeta$).**
For every $\sigma \in \mathbb{R}$ and every $k < 0$, $\zeta$ does not have vertical-line order $k$ along $\mathrm{Re}(s) = \sigma$.

*Proof.* If $\sigma \ge 2$, then $|\zeta(\sigma + it)| \ge \tfrac14$ for all $t \in \mathbb{R}$ (`RiemannZeta.one_fourth_le_norm_riemannZeta_of_two_le_re`). Any bound $|\zeta(\sigma + it)| \le C|t|^k$ with $k < 0$ would send $C t^k \to 0 < \tfrac14$ as $t \to +\infty$, a contradiction.

If $\sigma < 2$ and $\zeta$ had vertical-line order $k < 0$ at $\sigma$, then combining this with $|\zeta(3 + it)| \le \tfrac32$ (vertical-line order $0$ at $\sigma_2 = 3$) via Phragmén–Lindelöf strip interpolation yields vertical-line order $k' = \frac{k}{3 - \sigma} < 0$ at $\sigma = 2 \in [\sigma, 3]$, contradicting the $\sigma \ge 2$ case. $\square$

**Theorem 3.3 (Sharp unconditional non-decay on $\mathbb{R}$).**
For every $\sigma \in \mathbb{R}$ and every $k < \max(0, \tfrac12 - \sigma)$, $\zeta$ does not have vertical-line growth order $k$ along $\mathrm{Re}(s) = \sigma$. Consequently,

$$
\mu_\zeta(\sigma) \ge \max\left(0, \frac12 - \sigma\right) \qquad \text{for every } \sigma \in \mathbb{R}.
$$

*Proof.* For $k < 0$, this is Lemma 3.2. For $\sigma < \tfrac12$ and $k < \tfrac12 - \sigma$, suppose $|\zeta(\sigma + it)| \le C|t|^k$ for $|t| \ge T_0$. Setting $s := (1 - \sigma) - it$ so $1 - s = \sigma + it$ and $\mathrm{Re}(s) = 1 - \sigma > \tfrac12$, Theorem 3.1 with $B = 1 - \sigma$, the functional equation, and conjugation symmetry $|\zeta(1 - \sigma + it)| = |\zeta(s)|$ give for $|t| \ge \max(T_0, 1)$:

$$
c |t|^{1/2 - \sigma} |\zeta(1 - \sigma + it)| \le |\chi(s) \zeta(s)| = |\zeta(\sigma + it)| \le C |t|^k.
$$

Thus $\zeta$ would have vertical-line order $k - (\tfrac12 - \sigma) < 0$ at $1 - \sigma$, contradicting Lemma 3.2. Taking the infimum over nonempty nonnegative admissible orders yields $\mu_\zeta(\sigma) \ge \max(0, \tfrac12 - \sigma)$. $\square$

---

## 4. Equivalence with $\mu_\zeta(\sigma)$ and Conditional Consequences of RH

**Theorem 4.1 (Three-way equivalence).**
Unconditionally, the following three statements are equivalent:
1. the Lindelöf hypothesis (`LindelofHypothesis`);
2. $\mu_\zeta(\tfrac12) = 0$;
3. $\mu_\zeta(\sigma) = \max(0, \tfrac12 - \sigma)$ for every $\sigma \in \mathbb{R}$.

*Proof.* $(1) \Leftrightarrow (2)$ follows directly from conjugation symmetry $|\zeta(\tfrac12 - it)| = |\zeta(\tfrac12 + it)|$, nonnegativity $\mu_\zeta(\tfrac12) \ge 0$, and the infimum definition of $\mu_\zeta(\tfrac12)$. $(3) \Rightarrow (2)$ holds by setting $\sigma = \tfrac12$. For $(1) \Rightarrow (3)$, Phragmén–Lindelöf interpolation on $[\tfrac12, 2]$ together with the functional equation and Stirling's upper bound gives $|\zeta(\sigma + it)| \le C_{\varepsilon, a}|t|^{\max(0, 1/2 - \sigma) + \varepsilon}$ for all $\sigma \ge a$, $|t| \ge 2$ (`LindelofHypothesis.zeta_bound_of_le`), so $\mu_\zeta(\sigma) \le \max(0, \tfrac12 - \sigma)$; Theorem 3.3 supplies the reverse inequality. $\square$

Combined with PaperLib's formalization of Littlewood's theorem [3, 6] (`RiemannHypothesis.lindelofHypothesis`, via Borel–Carathéodory on $\log \zeta$, Hadamard three-circles, and Phragmén–Lindelöf strip crossing), we obtain:

**Corollary 4.2 (Exact Lindelöf exponent under RH).**
Assuming `RiemannHypothesis`, `LindelofHypothesis` holds and $\mu_\zeta(\sigma) = \max(0, \tfrac12 - \sigma)$ for every $\sigma \in \mathbb{R}$.

**Theorem 4.3 (Higher derivatives under RH).**
Assume `RiemannHypothesis`. For every integer $n \in \mathbb{N}$:
1. $\mu_{\zeta^{(n)}}(\sigma) \le \max(0, \tfrac12 - \sigma)$ for every $\sigma \in \mathbb{R}$;
2. for any compact interval $[\sigma_1, \sigma_2] \subset \mathbb{R}$ and $\varepsilon > 0$, there exist $C > 0$ and $T_0 \ge 1$ such that $|\zeta^{(n)}(\sigma + it)| \le C|t|^{\max(0, 1/2 - \sigma) + \varepsilon}$ for all $\sigma \in [\sigma_1, \sigma_2]$ and $|t| \ge T_0$;
3. on the critical line, $\zeta^{(n)}(\tfrac12 + it) = O_\varepsilon(|t|^\varepsilon)$ as $|t| \to \infty$ for every $\varepsilon > 0$.

*Proof.* Since $\zeta$ is holomorphic on $\lbrace z \in \mathbb{C} : \mathrm{Re}(z) > a,\quad |\mathrm{Im}(z)| > 1 \rbrace$ for every $a \in \mathbb{R}$ and has polynomial growth on closed vertical strips, PaperLib's Cauchy-strip theorem (`Lindelof.lindelofMu_iteratedDeriv_le` and `Lindelof.exists_uniform_strip_bound_iteratedDeriv_lindelofMu`) yields $\mu_{\zeta^{(n)}}(\sigma) \le \mu_\zeta(\sigma)$ and the uniform compact-strip bound with exponent $\mu_\zeta(\sigma) + \varepsilon$. Substituting Corollary 4.2 gives (1)–(3). $\square$

**Theorem 4.4 (Exact growth exponent of $1/\zeta(s)$ under RH).**
Assume `RiemannHypothesis`. For every $\sigma > \tfrac12$:
1. for every $k < 0$, $1/\zeta$ does not have vertical-line order $k$ along $\mathrm{Re}(s) = \sigma$;
2. $\mu_{1/\zeta}(\sigma) = 0$.

*Proof.* For $\sigma_0 \ge 2$, $|\zeta(\sigma_0 + it)| \le 2$ and $|\zeta(\sigma_0 + it)| \ge \tfrac14 > 0$, so $|1/\zeta(\sigma_0 + it)| \ge \tfrac12$, ruling out negative vertical-line order for $\sigma_0 \ge 2$. If $\tfrac12 < \sigma < 2$ and $1/\zeta$ had vertical-line order $k < 0$ at $\sigma$, then using $|1/\zeta(3 + it)| \le \zeta(3)$ (order $0$ at $3$), holomorphy of $1/\zeta$ on $\lbrace \mathrm{Re}(z) > \tfrac12,\quad |\mathrm{Im}(z)| > 2 \rbrace$ under RH, and Littlewood's reciprocal strip bound, Phragmén–Lindelöf interpolation between $\sigma$ and $3$ gives order $k / (3 - \sigma) < 0$ at $2$, contradicting $|1/\zeta(2 + it)| \ge \tfrac12$. Combined with Littlewood's bound $|1/\zeta(\sigma + it)| \le C_\varepsilon |t|^\varepsilon$ ($\varepsilon > 0$), this forces $\mu_{1/\zeta}(\sigma) = 0$. $\square$

**Proposition 4.5 (Hardy $Z$, moments, and logarithmic derivative under RH).**
Assume `RiemannHypothesis`. Then $Z(t) = O_\varepsilon(t^\varepsilon)$, $\int_0^T |\zeta(\tfrac12 + it)|^{2k} dt = O_\varepsilon(T^{1+\varepsilon})$ and $\int_0^T Z(t)^{2k} dt = O_\varepsilon(T^{1+\varepsilon})$ for all $k \in \mathbb{N}, \varepsilon > 0$, and for every $\sigma_0 > \tfrac12$ there exist $\alpha \in (0, 1)$ and $C > 0$ such that $|\zeta'(s)/\zeta(s)| \le C(\log \mathrm{Im} s)^\alpha$ for $\mathrm{Re} s \ge \sigma_0$ and $\mathrm{Im} s \ge 4$.

---

## 5. Dependence on the Riemann hypothesis

In `LindelofHypothesis.Core`, the proof of Corollary 4.2 applies Littlewood's theorem to RH. Theorems 4.3 and 4.4 and Proposition 4.5 also take RH as a hypothesis. The fourteen corollaries in `LindelofHypothesis.Unconditional` supply `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` for this argument. The lower bound in Theorem 3.3 and the equivalences in Theorem 4.1 are independent of RH.

PaperLib represents RH by a private axiom. The kernel checks these corollaries relative to that axiom. The build does not replay the proof announced by Alpöge [10] or its community edition [11].

---

## 6. Lean formalization and axiom audit

Built on `leanprover/lean4:v4.36.0` with `autoImplicit = false`, `relaxedAutoImplicit = false`, `warn.sorry = true`, and `warningAsError = true` (8,998 Lake jobs, zero `sorry`, zero warnings).

| Paper Result | Lean 4 Declaration | Observed `#print axioms` |
|---|---|---|
| Theorem 3.1 | `MathPapers.LindelofHypothesis.exists_norm_chi_factor_ge` | `propext`, `Classical.choice`, `Quot.sound` |
| Lemma 3.2 | `MathPapers.LindelofHypothesis.not_hasVerticalLineOrder_riemannZeta_of_lt_zero` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 3.3 | `MathPapers.LindelofHypothesis.not_hasVerticalLineOrder_riemannZeta_of_lt_max`, `max_zero_half_sub_le_lindelofMu_riemannZeta` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 4.1 | `MathPapers.LindelofHypothesis.lindelofHypothesis_iff_lindelofMu_eq_max` | `propext`, `Classical.choice`, `Quot.sound` |
| Corollary 4.2 (cond.) | `MathPapers.LindelofHypothesis.lindelofHypothesis_of_rh`, `lindelofMu_riemannZeta_eq_max_of_rh` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 4.3 (cond.) | `MathPapers.LindelofHypothesis.lindelofMu_iteratedDeriv_riemannZeta_le_max_of_rh`, `exists_uniform_iteratedDeriv_bound_of_rh`, `iteratedDeriv_critical_line_isBigO_of_rh` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 4.4 (cond.) | `MathPapers.LindelofHypothesis.not_hasVerticalLineOrder_inv_riemannZeta_of_lt_zero_of_rh`, `lindelofMu_inv_riemannZeta_eq_zero_of_rh` | `propext`, `Classical.choice`, `Quot.sound` |
| Proposition 4.5 (cond.) | `MathPapers.LindelofHypothesis.hardyZ_isBigO_of_rh`, `integral_even_moment_isBigO_of_rh`, `integral_hardyZ_pow_isBigO_of_rh`, `exists_norm_logDeriv_riemannZeta_le_log_rpow_of_rh` | `propext`, `Classical.choice`, `Quot.sound` |
| Corollaries using RH | `MathPapers.LindelofHypothesis.Unconditional.*` (14 theorems) | `propext`, `Classical.choice`, `Quot.sound`, `PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx✝` |

### AI-Assistance Disclosure

Peter Hense is the sole author and takes responsibility for the mathematics, formalization and exposition. AI coding agents assisted with the proofs and manuscript. The Lean 4 kernel (`v4.36.0`) independently checked the proofs, and `#print axioms` identified the assumptions of each audited declaration.

---

## References

1. Bernhard Riemann, *Ueber die Anzahl der Primzahlen unter einer gegebenen Grösse*, Monatsberichte der Königlichen Preußischen Akademie der Wissenschaften zu Berlin, November 1859, 671–680.
2. Ernst Lindelöf, *Quelques remarques sur la croissance de la fonction* $\zeta(s)$, Bulletin des Sciences Mathématiques (2) 32 (1908), 341–356.
3. John Edensor Littlewood, *Quelques conséquences de l'hypothèse que la fonction* $\zeta(s)$ *de Riemann n'a pas de zéros dans le demi-plan* $\mathrm{Re}(s) > 1/2$, Comptes rendus de l'Académie des sciences 154 (1912), 263–266.
4. Godfrey Harold Hardy and John Edensor Littlewood, *Contributions to the theory of the Riemann zeta-function and the theory of the distribution of primes*, Acta Mathematica 41 (1916), 119–196, DOI `10.1007/bf02422942`.
5. Harold M. Edwards, *Riemann's Zeta Function*, Academic Press, 1974.
6. Edward Charles Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press, 1986.
7. Samuel James Patterson, *An Introduction to the Theory of the Riemann Zeta-Function*, Cambridge University Press, 1988, DOI `10.1017/cbo9780511623707`.
8. Henryk Iwaniec and Emmanuel Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53, 2004, DOI `10.1090/coll/053`.
9. Hugh L. Montgomery and Robert C. Vaughan, *Multiplicative Number Theory I: Classical Theory*, Cambridge University Press, 2006, DOI `10.1017/cbo9780511618314`.
10. Levent Alpöge (with Claude), *Remark (Formal Lean 4 Proof of the Riemann Hypothesis and Dirichlet GRH)*, November 20, 2026, <https://alpo.ge/remark.pdf>.
11. Luke Sernau and leanprover-community, *riemann-hypothesis: Community Edition of the Lean 4 Formalization of RH and Dirichlet GRH*, November 2026, <https://github.com/leanprover-community/riemann-hypothesis>.
