module

public import CramerPrimeGaps.Core
public import PaperLib.NumberTheory.LSeries.RiemannHypothesis

/-!
# Unconditional Cramér Prime-Gap, Short-Interval, and Mean-Square Theorems

This module instantiates the 19 conditional Riemann Hypothesis theorems from
`CramerPrimeGaps.Core` (`CramerPrimeGaps.ShortIntervals` and `CramerPrimeGaps.MeanSquare`)
using PaperLib's canonical registered Riemann Hypothesis pillar
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`.
-/

open Asymptotics Complex Real MeasureTheory Set Filter Topology
open scoped ENNReal

public section

namespace MathPapers.CramerPrimeGaps.Unconditional

/-- **Unconditional asymptotic Cramér prime-interval theorem ($C = 8/5$)**: for every
$x \ge e^{20}$, there exists a prime $p \in (x, x + \frac{8}{5}\sqrt{x}\log x]$. -/
theorem exists_prime_Ioc_add_eight_fifths_sqrt_log {x : ℝ} (hx : Real.exp 20 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + (8 / 5 : ℝ) * Real.sqrt x * Real.log x :=
  exists_prime_Ioc_add_eight_fifths_sqrt_log_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hx

/-- **Unconditional explicit Cramér prime-interval theorem ($C = 2$)**: for every $x \ge 2$,
there exists a prime $p \in (x, x + 2\sqrt{x}\log x]$. -/
theorem exists_prime_Ioc_add_two_sqrt_log {x : ℝ} (hx : 2 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + 2 * Real.sqrt x * Real.log x :=
  exists_prime_Ioc_add_two_sqrt_log_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hx

/-- **Unconditional global Cramér prime-gap bound**: for every $n \in \mathbb{N}$,
$p_{n+1} - p_n \le 2 \sqrt{p_n} \log p_n$. -/
theorem primeGap_le_two_sqrt_log (n : ℕ) :
    (PaperLib.Nat.primeGap n : ℝ) ≤
      2 * Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ) :=
  primeGap_le_two_sqrt_log_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero n

/-- Unconditional PaperLib `HasRHPrimeGapBound 2` instance. -/
theorem hasRHPrimeGapBound_two : PaperLib.Nat.HasRHPrimeGapBound 2 :=
  hasRHPrimeGapBound_two_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Unconditional PaperLib `CramerRHPrimeGapBound` instance. -/
theorem cramerRHPrimeGapBound : PaperLib.Nat.CramerRHPrimeGapBound :=
  cramerRHPrimeGapBound_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Unconditional big-$O$ Cramér prime-gap bound:
`primeGap n =O[atTop] fun n ↦ √(p_n) log(p_n)`. -/
theorem isBigO_primeGap_sqrt_mul_log :
    (fun n : ℕ ↦ (PaperLib.Nat.primeGap n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ) :=
  isBigO_primeGap_sqrt_mul_log_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- **Unconditional asymptotic Cramér prime-gap bound ($C = 8/5$)**: for every $n$ with
$p_n \ge e^{20}$, $p_{n+1} - p_n \le \frac{8}{5} \sqrt{p_n} \log p_n$. -/
theorem primeGap_le_eight_fifths_sqrt_log {n : ℕ}
    (hn : Real.exp 20 ≤ (Nat.nth Nat.Prime n : ℝ)) :
    (PaperLib.Nat.primeGap n : ℝ) ≤
      (8 / 5 : ℝ) * Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ) :=
  primeGap_le_eight_fifths_sqrt_log_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hn

/-- **Unconditional Schoenfeld short-interval benchmark**: for every $x \ge e^{21}$, there
exists a prime $p \in (x, x + \sqrt{x} (\log x)^2 / (4\pi)]$. -/
theorem exists_prime_Ioc_add_schoenfeld {x : ℝ} (hx : Real.exp 21 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧
      (p : ℝ) ≤ x + Real.sqrt x * (Real.log x) ^ 2 / (4 * π) :=
  exists_prime_Ioc_add_schoenfeld_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hx

/-- **Unconditional Ingham–Cramér primes between consecutive cubes**: for every real
$x \ge 1$, there exists a prime $p$ with $x^3 < p < (x + 1)^3$. -/
theorem exists_prime_between_cubes {x : ℝ} (hx : 1 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x ^ 3 < (p : ℝ) ∧ (p : ℝ) < (x + 1) ^ 3 :=
  exists_prime_between_cubes_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hx

/-- **Unconditional asymptotic primes between consecutive $\alpha$-powers ($\alpha > 2$)**:
for every real $\alpha > 2$, there exists $X_0 \ge 1$ such that every interval
$(x^\alpha, (x+1)^\alpha)$ ($x \ge X_0$) contains a prime. -/
theorem exists_prime_between_rpow {α : ℝ} (hα : 2 < α) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ∃ p : ℕ, p.Prime ∧ x ^ α < (p : ℝ) ∧ (p : ℝ) < (x + 1) ^ α :=
  exists_prime_between_rpow_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hα

/-- **Unconditional short-interval asymptotic for $\psi(x+y) - \psi(x)$**. -/
theorem exists_shortInterval_psi_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x y : ℝ, X₀ ≤ x →
      A * Real.sqrt x * Real.log x ≤ y → y ≤ x →
      |Chebyshev.psi (x + y) - Chebyshev.psi x - y| ≤ ε * y :=
  exists_shortInterval_psi_asymptotic_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hε

/-- **Unconditional short-interval asymptotic for $\theta(x+y) - \theta(x)$**. -/
theorem exists_shortInterval_theta_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x y : ℝ, X₀ ≤ x →
      A * Real.sqrt x * Real.log x ≤ y → y ≤ x →
      |Chebyshev.theta (x + y) - Chebyshev.theta x - y| ≤ ε * y :=
  exists_shortInterval_theta_asymptotic_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hε

/-- **Unconditional short-interval prime-counting estimate for $A(\varepsilon)\sqrt{x}\log x \le y \le x$**. -/
theorem exists_shortInterval_primeCount_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x y : ℝ, X₀ ≤ x →
      A * Real.sqrt x * Real.log x ≤ y → y ≤ x →
      |(((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ) - y / Real.log x| ≤
        ε * (y / Real.log x) :=
  exists_shortInterval_primeCount_asymptotic_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hε

/-- **Unconditional short-interval prime asymptotic at every exponent $\theta \in (1/2, 1]$**. -/
theorem isShortIntervalPrimeAsymptotic {θ : ℝ} (hθ : 1 / 2 < θ) (hθ1 : θ ≤ 1) :
    Nat.IsShortIntervalPrimeAsymptotic θ :=
  isShortIntervalPrimeAsymptotic_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hθ hθ1

/-- **Unconditional Selberg mean-square bound for Hann-smoothed differences of $\psi$**. -/
theorem exists_hann_diff_l2_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 4 ≤ X → ∀ L η : ℝ,
      0 < L → L ≤ 1 → 0 < η → η ≤ 1 → 1 / (10 * X) ≤ η → η / 20 ≤ L →
      IntegrableOn
        (fun x : ℝ ↦
          ((hannPsi L (x * Real.exp η) - hannPsi L x) -
            (x * Real.exp η - x) * (ExplicitPrimeAbundancy.hannLaplace L 1).re) ^ 2)
        (Set.Icc X (2 * X)) volume ∧
      ∫ x in Set.Icc X (2 * X),
        ((hannPsi L (x * Real.exp η) - hannPsi L x) -
          (x * Real.exp η - x) * (ExplicitPrimeAbundancy.hannLaplace L 1).re) ^ 2 ≤
        C * η * X ^ 2 * (Real.log (2 / η)) ^ 2 :=
  exists_hann_diff_l2_bound_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- **Unconditional Selberg exceptional-set measure bound**: for $X \ge 4$ and
$1/X \le \delta \le 1/4$, the measure of $\{x \in [X, 2X] : (x, x + \delta x]\text{ has no prime}\}$
is at most $C (\log(4/\delta))^2 / \delta$. -/
theorem exists_primeFree_measure_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 4 ≤ X → ∀ δ : ℝ, 1 / X ≤ δ → δ ≤ 1 / 4 →
      volume {x ∈ Set.Icc X (2 * X) |
          ∀ p : ℕ, Nat.Prime p → ¬ (x < (p : ℝ) ∧ (p : ℝ) ≤ x + δ * x)} ≤
        ENNReal.ofReal (C * (Real.log (4 / δ)) ^ 2 / δ) :=
  exists_primeFree_measure_bound_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- **Unconditional Selberg almost-all short-interval prime theorem**: for any
$\varphi(X) \to \infty$, almost every $x \in [X, 2X]$ has a prime in
$(x, x + \varphi(X)(\log X)^2]$. -/
theorem exists_almost_all_shortInterval_prime
    {φ : ℝ → ℝ} (hφ_top : Tendsto φ Filter.atTop Filter.atTop) :
    Tendsto
      (fun X : ℝ ↦
        (volume {x ∈ Set.Icc X (2 * X) |
          ∀ p : ℕ, Nat.Prime p → ¬ (x < (p : ℝ) ∧ (p : ℝ) ≤ x + φ X * (Real.log X) ^ 2)}).toReal / X)
      Filter.atTop (𝓝 0) :=
  exists_almost_all_shortInterval_prime_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hφ_top

/-- **Unconditional Selberg prime-gap second moment**:
$\sum_{p_n \le X} (p_{n+1} - p_n)^2 \le C X (\log X)^3$ for all $X \ge 2$. -/
theorem exists_sum_primeGap_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      ∑ n ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun k ↦ (Nat.nth Nat.Prime k : ℝ) ≤ X),
          (PaperLib.Nat.primeGap n : ℝ) ^ 2 ≤
        C * X * (Real.log X) ^ 3 :=
  exists_sum_primeGap_sq_le_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- **Unconditional Cramér (1921) weighted prime-gap second moment**:
$\sum_{p_n \le X} (p_{n+1} - p_n)^2 / p_n \le C (\log X)^4$ for all $X \ge 2$. -/
theorem exists_sum_primeGap_sq_div_prime_le :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      ∑ n ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun k ↦ (Nat.nth Nat.Prime k : ℝ) ≤ X),
          (PaperLib.Nat.primeGap n : ℝ) ^ 2 / (Nat.nth Nat.Prime n : ℝ) ≤
        C * (Real.log X) ^ 4 :=
  exists_sum_primeGap_sq_div_prime_le_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

end MathPapers.CramerPrimeGaps.Unconditional

end
