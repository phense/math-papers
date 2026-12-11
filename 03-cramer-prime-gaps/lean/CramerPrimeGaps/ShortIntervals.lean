module

public import CramerPrimeGaps.HannDiff
public import PaperLib.NumberTheory.Prime.PrimeGap.Cramer
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
public import PaperLib.NumberTheory.RiemannHypothesis.VonKoch
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSums
import PaperLib.NumberTheory.ExplicitPrimeBounds.ChebyshevDiff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum.Prime

/-!
# Cramér Prime-Gap Bounds, Primes Between Cubes, and Short-Interval Asymptotics under RH

This module deduces Cramér's sharp conditional $O(\sqrt{p_n} \log p_n)$ prime-gap bounds and the
full short-interval Prime Number Theorem above $x^{1/2}$ from `RiemannHypothesis`, strictly under
standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Chebyshev difference helper (`psi_sub_theta_le_const_sqrt`)**:
   $\psi(x) - \vartheta(x) \le 150 \sqrt{x}$ uniformly for all $x \ge 1$.
2. **Global explicit Cramér prime-gap bound (`exists_prime_Ioc_add_two_sqrt_log_of_rh`,
   `primeGap_le_two_sqrt_log_of_rh`, `cramerRHPrimeGapBound_of_rh`)**:
   every $x \ge 2$ admits a prime $p \in (x, x + 2\sqrt{x} \log x]$, via our Hann difference
   explicit formula + three-band zero-sum bounds for $x \ge e^{14}$ (`HannDiff.lean`) and a
   106-prime certified ladder covering $[2, 1\,220\,839) \supset [2, e^{14}]$.
3. **Asymptotically sharper constant $C = 8/5$ (`exists_prime_Ioc_add_eight_fifths_sqrt_log_of_rh`,
   `primeGap_le_eight_fifths_sqrt_log_of_rh`)**:
   valid for all $x \ge e^{20}$ using the same parameterized three-band engine with
   $L = \frac{8}{15} \frac{\log x}{\sqrt{x}}$.
4. **Direct-differencing benchmark, cubes, and $\alpha$-powers (`exists_prime_Ioc_of_abs_theta_sub_le`,
   `exists_prime_Ioc_add_schoenfeld_of_rh`, `exists_prime_between_cubes_of_rh`,
   `exists_prime_between_rpow_of_rh`)**:
   under RH, a prime lies strictly between $x^3$ and $(x+1)^3$ for *every* real $x \ge 1$ (without
   threshold), proved via `exists_prime_Ioc_add_two_sqrt_log_of_rh` for $x \ge 75$ and a 99-prime
   certified cube ladder for $1 \le x^3 < 430\,357$.
5. **Short-interval Prime Number Theorem (`exists_shortInterval_psi_asymptotic_of_rh`,
   `exists_shortInterval_theta_asymptotic_of_rh`, `exists_shortInterval_primeCount_asymptotic_of_rh`,
   `isShortIntervalPrimeAsymptotic_of_rh`)**:
   for each $\varepsilon > 0$, the relative errors for $\psi$, $\vartheta$, and prime counts are
   at most $\varepsilon$ for $x \ge X_0(\varepsilon)$ and $A(\varepsilon)\sqrt{x}\log x \le y \le x$, yielding
   `Nat.IsShortIntervalPrimeAsymptotic θ` for every $\theta \in (1/2, 1]$.
-/

open Asymptotics Complex Filter Finset Real Set
open scoped Topology

namespace MathPapers.CramerPrimeGaps

public section

/-! ### 1. Elementary Exponential, Logarithmic, and Chebyshev Helpers -/

private lemma exp_le_one_div_one_sub {L : ℝ} (hL1 : L < 1) :
    Real.exp L ≤ 1 / (1 - L) := by
  have hden : 0 < 1 - L := sub_pos.mpr hL1
  rw [le_div_iff₀ hden]
  calc Real.exp L * (1 - L) ≤ Real.exp L * Real.exp (-L) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-L)]) (Real.exp_pos L).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma exp_one_sub_le_div {L : ℝ} (_hL0 : 0 ≤ L) (hL1 : L < 1) :
    Real.exp L - 1 ≤ L / (1 - L) := by
  have h1 := exp_le_one_div_one_sub hL1
  have hden : 0 < 1 - L := sub_pos.mpr hL1
  have heq : 1 / (1 - L) - 1 = L / (1 - L) := by
    field_simp [hden.ne']
    ring
  linarith

private lemma log_three_pi_lt : Real.log (3 * π) < 9 / 4 := by
  have hpow : (2116 / 1000 : ℝ) ^ 3 ≤ Real.exp (9 / 4 : ℝ) :=
    ExplicitPrimeAbundancy.exp_ge_pow_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3pi : 3 * π < (2116 / 1000 : ℝ) ^ 3 := by
    have hpi := Real.pi_lt_d4
    have hnum : 3 * (3.1416 : ℝ) < (2116 / 1000 : ℝ) ^ 3 := by norm_num
    linarith
  exact (Real.log_lt_iff_lt_exp (by positivity)).mpr (h3pi.trans_le hpow)

private lemma exp_14_lt : Real.exp 14 < 1220000 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he14 : Real.exp 14 = (Real.exp 1) ^ 14 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [he14]
  have hpow : (Real.exp 1) ^ 14 < (2.7182818286 : ℝ) ^ 14 :=
    pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  linarith [show (2.7182818286 : ℝ) ^ 14 < 1220000 by norm_num]

private lemma exp_14_gt : (1046 : ℝ) ^ 2 ≤ Real.exp 14 := by
  have he : (2.71828 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he14 : Real.exp 14 = (Real.exp 1) ^ 14 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [he14]
  have hpow : (2.71828 : ℝ) ^ 14 ≤ (Real.exp 1) ^ 14 := pow_le_pow_left₀ (by norm_num) he 14
  linarith [show (1046 : ℝ) ^ 2 ≤ (2.71828 : ℝ) ^ 14 by norm_num]

private lemma exp_20_gt : (20589 : ℝ) ^ 2 ≤ Real.exp 20 := by
  have he : (2.71828 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he20 : Real.exp 20 = (Real.exp 1) ^ 20 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [he20]
  have hpow : (2.71828 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) he 20
  linarith [show (20589 : ℝ) ^ 2 ≤ (2.71828 : ℝ) ^ 20 by norm_num]

private lemma exp_4_lt : Real.exp 4 < 55 := by
  have he : Real.exp 1 < 2.7183 := by linarith [Real.exp_one_lt_d9]
  have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [he4]
  have hpow : (Real.exp 1) ^ 4 < (2.7183 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  linarith only [hpow, show (2.7183 : ℝ) ^ 4 < 55 by norm_num]

private lemma exp_three_halves_lt : Real.exp (3 / 2 : ℝ) < 45 / 10 := by
  have he : Real.exp 1 < 2.7183 := by linarith [Real.exp_one_lt_d9]
  have he_sq : (Real.exp (3 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 3 := by
    rw [sq, ← Real.exp_add, show (3 / 2 : ℝ) + 3 / 2 = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
  have hpow : (Real.exp 1) ^ 3 < (2.7183 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  have hsq_lt : (Real.exp (3 / 2 : ℝ)) ^ 2 < (45 / 10 : ℝ) ^ 2 := by
    linarith only [he_sq, hpow, show (2.7183 : ℝ) ^ 3 < (45 / 10 : ℝ) ^ 2 by norm_num]
  nlinarith only [hsq_lt, Real.exp_pos (3 / 2 : ℝ)]

private lemma sqrt_exp_eq_exp_half (y : ℝ) : Real.sqrt (Real.exp y) = Real.exp (y / 2) := by
  rw [show Real.exp y = (Real.exp (y / 2)) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring,
    Real.sqrt_sq (Real.exp_pos _).le]

private lemma log_div_sqrt_le {u₀ sx₀ x : ℝ} (hu₀ : 2 ≤ u₀) (hsx₀_pos : 0 < sx₀)
    (hsx₀ : sx₀ ≤ Real.sqrt (Real.exp u₀)) (hx : Real.exp u₀ ≤ x) :
    Real.log x / Real.sqrt x ≤ u₀ / sx₀ := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos u₀) hx
  set u : ℝ := Real.log x
  set d : ℝ := u - u₀
  have hu_ge : u₀ ≤ u := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hd_nn : 0 ≤ d := sub_nonneg.mpr hu_ge
  have hsx_eq : Real.sqrt x = Real.exp (u / 2) := by
    calc Real.sqrt x = Real.sqrt (Real.exp u) := by rw [Real.exp_log hx_pos]
      _ = Real.exp (u / 2) := sqrt_exp_eq_exp_half u
  have hexp_d : Real.exp (u₀ / 2) * Real.exp (d / 2) = Real.sqrt x := by
    rw [← Real.exp_add, hsx_eq]
    congr 1
    dsimp only [d]
    ring
  have hpoly : u / u₀ ≤ Real.exp (d / 2) := by
    have hadd : 1 + d / 2 ≤ Real.exp (d / 2) := by linarith [Real.add_one_le_exp (d / 2)]
    have hdu : d / u₀ ≤ d / 2 := div_le_div_of_nonneg_left hd_nn (by norm_num) hu₀
    have hu_eq : u / u₀ = 1 + d / u₀ := by
      have hu₀_pos : 0 < u₀ := by linarith
      dsimp only [d]; field_simp [hu₀_pos.ne']; ring
    linarith
  have hsx₀_le_exp : sx₀ ≤ Real.exp (u₀ / 2) := by
    simpa only [sqrt_exp_eq_exp_half] using hsx₀
  have hmul : sx₀ * (u / u₀) ≤ Real.sqrt x := by
    calc sx₀ * (u / u₀) ≤ Real.exp (u₀ / 2) * Real.exp (d / 2) :=
          mul_le_mul hsx₀_le_exp hpoly (div_nonneg (by linarith) (by linarith))
            (Real.exp_pos _).le
      _ = Real.sqrt x := hexp_d
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  rw [div_le_div_iff₀ hsx_pos hsx₀_pos]
  have hu₀_pos : 0 < u₀ := by linarith
  have hmul' := mul_le_mul_of_nonneg_right hmul hu₀_pos.le
  calc u * sx₀ = sx₀ * (u / u₀) * u₀ := by field_simp [hu₀_pos.ne']
    _ ≤ Real.sqrt x * u₀ := hmul'
    _ = u₀ * Real.sqrt x := by ring

private lemma log_sq_div_sqrt_le {u₀ sx₀ x : ℝ} (hu₀ : 4 ≤ u₀) (hsx₀_pos : 0 < sx₀)
    (hsx₀ : sx₀ ≤ Real.sqrt (Real.exp u₀)) (hx : Real.exp u₀ ≤ x) :
    (Real.log x) ^ 2 / Real.sqrt x ≤ u₀ ^ 2 / sx₀ := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos u₀) hx
  set u : ℝ := Real.log x
  set d : ℝ := u - u₀
  have hu_ge : u₀ ≤ u := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hd_nn : 0 ≤ d := sub_nonneg.mpr hu_ge
  have hsx_eq : Real.sqrt x = Real.exp (u / 2) := by
    calc Real.sqrt x = Real.sqrt (Real.exp u) := by rw [Real.exp_log hx_pos]
      _ = Real.exp (u / 2) := sqrt_exp_eq_exp_half u
  have hexp_d : Real.exp (u₀ / 2) * Real.exp (d / 2) = Real.sqrt x := by
    rw [← Real.exp_add, hsx_eq]
    congr 1
    dsimp only [d]
    ring
  have hexp_sum : 1 + (d / 2) + (d / 2) ^ 2 / 2 ≤ Real.exp (d / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ d / 2) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have hu_poly : (u / u₀) ^ 2 ≤ 1 + (d / 2) + (d / 2) ^ 2 / 2 := by
    have hu₀_pos : 0 < u₀ := by linarith
    have hu_eq : (u / u₀) ^ 2 = 1 + (2 / u₀) * d + (1 / u₀ ^ 2) * d ^ 2 := by
      dsimp only [d]; field_simp [hu₀_pos.ne']; ring
    have h1 : (2 / u₀) * d ≤ d / 2 := by
      have : 2 / u₀ ≤ 1 / 2 := by rw [div_le_div_iff₀ hu₀_pos (by norm_num)]; linarith
      nlinarith
    have h2 : (1 / u₀ ^ 2) * d ^ 2 ≤ (d / 2) ^ 2 / 2 := by
      have hu₀_sq : 16 ≤ u₀ ^ 2 := by nlinarith
      have : 1 / u₀ ^ 2 ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have : (d / 2) ^ 2 / 2 = (1 / 8) * d ^ 2 := by ring
      nlinarith [sq_nonneg d]
    linarith
  have hsx₀_le_exp : sx₀ ≤ Real.exp (u₀ / 2) := by
    simpa only [sqrt_exp_eq_exp_half] using hsx₀
  have hmul : sx₀ * (u / u₀) ^ 2 ≤ Real.sqrt x := by
    calc sx₀ * (u / u₀) ^ 2 ≤ Real.exp (u₀ / 2) * Real.exp (d / 2) :=
          mul_le_mul hsx₀_le_exp (hu_poly.trans hexp_sum) (sq_nonneg _) (Real.exp_pos _).le
      _ = Real.sqrt x := hexp_d
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hu₀_pos : 0 < u₀ := by linarith
  rw [div_le_div_iff₀ hsx_pos hsx₀_pos]
  have hmul' := mul_le_mul_of_nonneg_right hmul (sq_nonneg u₀)
  calc u ^ 2 * sx₀ = sx₀ * (u / u₀) ^ 2 * u₀ ^ 2 := by field_simp [hu₀_pos.ne']
    _ ≤ Real.sqrt x * u₀ ^ 2 := hmul'
    _ = u₀ ^ 2 * Real.sqrt x := by ring

/-- Uniform bound $\psi(x) - \vartheta(x) \le 150 \sqrt{x}$ for all real $x \ge 1$. -/
theorem psi_sub_theta_le_const_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 150 * Real.sqrt x := by
  by_cases hx750 : 750000 ≤ x
  · exact (ExplicitPrimeAbundancy.psi_sub_theta_le_two_point_two_sqrt hx750).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg x))
  · push Not at hx750
    have hbd := Chebyshev.psi_sub_theta_le_sqrt_mul_log_sq_div hx
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hx20 : x < (2 : ℝ) ^ (20 : ℕ) := lt_of_lt_of_le hx750 (by norm_num)
    have hlog_lt : Real.log x < 20 * Real.log 2 := by
      have h1 := Real.log_lt_log (by linarith) hx20
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    have hlog_sq_lt : (Real.log x) ^ 2 ≤ 400 * (Real.log 2) ^ 2 := by
      have hsq : (Real.log x) ^ 2 ≤ (20 * Real.log 2) ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog_lt.le 2
      linarith
    have hdiv : (Real.log x) ^ 2 / (2 * Real.log 2) ≤ 200 * Real.log 2 := by
      calc (Real.log x) ^ 2 / (2 * Real.log 2)
          ≤ (400 * (Real.log 2) ^ 2) / (2 * Real.log 2) :=
            div_le_div_of_nonneg_right hlog_sq_lt (by positivity)
        _ = 200 * Real.log 2 := by field_simp [hlog2_pos.ne']; ring
    have h200 : 200 * Real.log 2 ≤ 150 := by
      have hlog2_lt : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
      linarith
    calc Chebyshev.psi x - Chebyshev.theta x
        ≤ Real.sqrt x * (Real.log x) ^ 2 / (2 * Real.log 2) := hbd
      _ = Real.sqrt x * ((Real.log x) ^ 2 / (2 * Real.log 2)) := by ring
      _ ≤ Real.sqrt x * 150 :=
          mul_le_mul_of_nonneg_left (hdiv.trans h200) (Real.sqrt_nonneg x)
      _ = 150 * Real.sqrt x := by ring

private lemma nth_prime_succ_le_of_lt {n p : ℕ} (hp : p.Prime)
    (hgt : Nat.nth Nat.Prime n < p) : Nat.nth Nat.Prime (n + 1) ≤ p := by
  have hcount : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  have hlt : n < Nat.count Nat.Prime p :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
      (show Nat.nth Nat.Prime n < Nat.nth Nat.Prime (Nat.count Nat.Prime p) by rwa [hcount])
  exact ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hlt).trans_eq hcount

private lemma sqrt_one_add_le {r r_max : ℝ} (_hr0 : 0 ≤ r) (hr : r ≤ r_max) (hmax : 0 ≤ r_max) :
    Real.sqrt (1 + r) ≤ 1 + r_max / 2 := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [sq_nonneg r_max]

private structure HannBandCoeffs where
  main_lo : ℝ
  b1_const : ℝ
  b1_invu : ℝ
  b2_const : ℝ
  b2_invu : ℝ
  b3_const : ℝ
  b3_invu : ℝ
  left_invu : ℝ
  pt_invu : ℝ

private noncomputable def mkHannCoeffs (C u₀ sx₀ L_max r_max : ℝ) : HannBandCoeffs :=
  let α : ℝ := C / 3
  let pi_lo : ℝ := 31415 / 10000
  let log3pi_hi : ℝ := 9 / 4
  let expL_hi : ℝ := 1 / (1 - L_max)
  let c_gap_lo : ℝ := C - α * expL_hi
  let c_gap_hi : ℝ := C - α
  let s12 : ℝ := 1 / (1 - L_max / 2) + (1 + r_max / 2)
  let Y1_lo_c : ℝ := 2 / c_gap_hi
  let Y1_hi_c : ℝ := 2 * expL_hi / c_gap_lo
  { main_lo := c_gap_lo * (1 - L_max / 2)
    b1_const := 2 * c_gap_hi * (Y1_hi_c / (2 * pi_lo)) * (1 / 2)
    b1_invu := -2 * c_gap_hi * (Y1_hi_c / (2 * pi_lo)) * 5 +
      2 * c_gap_hi * (2 * u₀ ^ 2 + 22 * u₀) / sx₀
    b2_const := 2 * s12 * log3pi_hi / (4 * pi_lo)
    b2_invu := -2 * s12 * log3pi_hi / (4 * pi_lo) * (11 / 2) +
      2 * s12 * (4 * u₀ ^ 2 + 46 * u₀) / (Y1_lo_c * sx₀)
    b3_const := 2 * s12 * (4 / 135) / pi_lo ^ 2 * (3 / 2)
    b3_invu := -2 * s12 * (4 / 135) / pi_lo ^ 2 * (7 / 2) +
      2 * s12 * (8 / 15) / pi_lo * (α * (4 * u₀ ^ 2 + 51 * u₀) / (3 * pi_lo * sx₀))
    left_invu := 2 * (u₀ ^ 2 + 29 * u₀ + 68) / sx₀ ^ 2
    pt_invu := (22 / 10) * (1 + r_max / 2) }

private def hannMarginOk (C u₀ sx₀ L_max r_max : ℝ) : Prop :=
  let c := mkHannCoeffs C u₀ sx₀ L_max r_max
  (c.b1_const + c.b2_const + c.b3_const) +
    max 0 (c.b1_invu + c.b2_invu + c.b3_invu + c.left_invu + c.pt_invu) / u₀ < c.main_lo

private lemma hann_band1_bound {c_gap_hi Y1_hi_c u₀ sx₀ sx u x₁ x₂ Y₁ : ℝ}
    (hcga_nn : 0 ≤ c_gap_hi) (_hY1_c_nn : 0 ≤ Y1_hi_c) (hsx₀_pos : 0 < sx₀)
    (hsx_pos : 0 < sx) (hu_pos : 0 < u) (h10_u : 10 ≤ u)
    (hpi_lo : (31415 / 10000 : ℝ) ≤ π)
    (hY₁_ge10 : 10 ≤ Y₁) (hY₁_2pi_ge1 : 1 ≤ Y₁ / (2 * π))
    (hY₁_hi_sxu : Y₁ ≤ Y1_hi_c * (sx / u))
    (hlogY₁_2pi : Real.log (Y₁ / (2 * π)) ≤ u / 2 - 4) (hlogY₁_ub : Real.log Y₁ ≤ u / 2)
    (hpref : (x₂ - x₁) / Real.sqrt x₁ ≤ c_gap_hi * u)
    (hlog_div_sx : u / sx ≤ u₀ / sx₀) (hlog_sq_div_sx : u ^ 2 / sx ≤ u₀ ^ 2 / sx₀) :
    let pi_lo : ℝ := 31415 / 10000
    let b1_const : ℝ := 2 * c_gap_hi * (Y1_hi_c / (2 * pi_lo)) * (1 / 2)
    let b1_invu : ℝ := -2 * c_gap_hi * (Y1_hi_c / (2 * pi_lo)) * 5 +
      2 * c_gap_hi * (2 * u₀ ^ 2 + 22 * u₀) / sx₀
    2 * (((x₂ - x₁) / Real.sqrt x₁) * (ExplicitPrimeAbundancy.zetaZeroCount Y₁ : ℝ)) ≤
      (b1_const + b1_invu / u) * (sx * u) := by
  intro pi_lo b1_const b1_invu
  have hY₁_pos : 0 < Y₁ := by linarith only [hY₁_ge10]
  have hN_abs := ExplicitPrimeAbundancy.abs_zetaZeroCount_sub_main_le hY₁_ge10
  have hN_ub : (ExplicitPrimeAbundancy.zetaZeroCount Y₁ : ℝ) ≤
      (Y₁ / (2 * π)) * (Real.log (Y₁ / (2 * π)) - 1) + 4 * Real.log Y₁ + 22 := by
    have h1 := (abs_le.mp hN_abs).2
    have h78 : (7 / 8 : ℝ) ≤ 1 := by norm_num
    linarith only [h1, h78]
  have hlogY1_pos : 0 ≤ u / 2 - 5 := by linarith only [h10_u]
  have hmain_N : (Y₁ / (2 * π)) * (Real.log (Y₁ / (2 * π)) - 1) ≤
      (Y1_hi_c / (2 * pi_lo)) * (sx / u) * (u / 2 - 5) := by
    have hpi_lo_pos : 0 < pi_lo := by dsimp only [pi_lo]; norm_num
    have hpi_lo' : pi_lo ≤ π := hpi_lo
    have hY1pi : Y₁ / (2 * π) ≤ (Y1_hi_c / (2 * pi_lo)) * (sx / u) := by
      calc Y₁ / (2 * π) ≤ Y₁ / (2 * pi_lo) :=
            div_le_div_of_nonneg_left hY₁_pos.le (by positivity) (by linarith only [hpi_lo'])
        _ ≤ (Y1_hi_c * (sx / u)) / (2 * pi_lo) :=
            div_le_div_of_nonneg_right hY₁_hi_sxu (by positivity)
        _ = (Y1_hi_c / (2 * pi_lo)) * (sx / u) := by ring
    have hfactor : Real.log (Y₁ / (2 * π)) - 1 ≤ u / 2 - 5 := by linarith only [hlogY₁_2pi]
    have h2 : (Y₁ / (2 * π)) * (Real.log (Y₁ / (2 * π)) - 1) ≤
        (Y₁ / (2 * π)) * (u / 2 - 5) :=
      mul_le_mul_of_nonneg_left hfactor (div_nonneg hY₁_pos.le (by positivity))
    exact h2.trans (mul_le_mul_of_nonneg_right hY1pi hlogY1_pos)
  have hN_poly : (ExplicitPrimeAbundancy.zetaZeroCount Y₁ : ℝ) ≤
      (Y1_hi_c / (2 * pi_lo)) * (sx / u) * (u / 2 - 5) + (2 * u + 22) := by
    linarith only [hN_ub, hmain_N, hlogY₁_ub]
  have hN_nn : 0 ≤ (ExplicitPrimeAbundancy.zetaZeroCount Y₁ : ℝ) := Nat.cast_nonneg _
  have hcgu_nn : 0 ≤ c_gap_hi * u := mul_nonneg hcga_nn hu_pos.le
  have hstep1 : 2 * (((x₂ - x₁) / Real.sqrt x₁) * (ExplicitPrimeAbundancy.zetaZeroCount Y₁ : ℝ)) ≤
      2 * (c_gap_hi * u * ((Y1_hi_c / (2 * pi_lo)) * (sx / u) * (u / 2 - 5) + (2 * u + 22))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hpref hN_poly hN_nn hcgu_nn) (by norm_num)
  have htail : 2 * (c_gap_hi * u * (2 * u + 22)) ≤
      (2 * c_gap_hi * (2 * u₀ ^ 2 + 22 * u₀) / sx₀) * sx := by
    have hpoly_sx : (2 * u ^ 2 + 22 * u) / sx ≤ (2 * u₀ ^ 2 + 22 * u₀) / sx₀ := by
      calc (2 * u ^ 2 + 22 * u) / sx = 2 * (u ^ 2 / sx) + 22 * (u / sx) := by ring
        _ ≤ 2 * (u₀ ^ 2 / sx₀) + 22 * (u₀ / sx₀) := by gcongr
        _ = (2 * u₀ ^ 2 + 22 * u₀) / sx₀ := by ring
    have hmul := mul_le_mul_of_nonneg_left hpoly_sx hsx_pos.le
    rw [mul_div_cancel₀ _ hsx_pos.ne'] at hmul
    rw [mul_comm sx] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 * c_gap_hi)
    linarith only [hmul2, show 2 * (c_gap_hi * u * (2 * u + 22)) = 2 * c_gap_hi * (2 * u ^ 2 + 22 * u) by ring,
      show 2 * c_gap_hi * ((2 * u₀ ^ 2 + 22 * u₀) / sx₀ * sx) =
        (2 * c_gap_hi * (2 * u₀ ^ 2 + 22 * u₀) / sx₀) * sx by ring]
  have heq : 2 * (c_gap_hi * u * ((Y1_hi_c / (2 * pi_lo)) * (sx / u) * (u / 2 - 5))) +
      (2 * c_gap_hi * (2 * u₀ ^ 2 + 22 * u₀) / sx₀) * sx =
      (b1_const + b1_invu / u) * (sx * u) := by
    dsimp only [b1_const, b1_invu]
    field_simp [hu_pos.ne']
    ring
  have hexpand :
      2 * (c_gap_hi * u * ((Y1_hi_c / (2 * pi_lo)) * (sx / u) * (u / 2 - 5) + (2 * u + 22))) =
      2 * (c_gap_hi * u * ((Y1_hi_c / (2 * pi_lo)) * (sx / u) * (u / 2 - 5))) +
        2 * (c_gap_hi * u * (2 * u + 22)) := by ring
  have hlog_ge0 : 0 ≤ Real.log (Y₁ / (2 * π)) := Real.log_nonneg hY₁_2pi_ge1
  have _unused := hlog_ge0
  linarith only [hstep1, hexpand, htail, heq]

private lemma hann_band2_bound {s12 Y1_lo_c u₀ sx₀ sx u x₁ x₂ Y₁ Y₂ : ℝ}
    (hs12_nn : 0 ≤ s12) (hY1_c_pos : 0 < Y1_lo_c) (hsx₀_pos : 0 < sx₀)
    (hsx_pos : 0 < sx) (hu_pos : 0 < u) (hpi_lo : (31415 / 10000 : ℝ) ≤ π)
    (hY₁_ge10 : 10 ≤ Y₁) (hY₁_le_Y₂ : Y₁ ≤ Y₂)
    (hY₁_2pi_ge1 : 1 ≤ Y₁ / (2 * π)) (hY₂_2pi_ge1 : 1 ≤ Y₂ / (2 * π))
    (hY₂_div_Y₁_le : Y₂ / Y₁ ≤ 3 * π) (hY₁_lo_sxu : Y1_lo_c * (sx / u) ≤ Y₁)
    (hs₁₂_ub : Real.sqrt x₁ + Real.sqrt x₂ ≤ s12 * sx)
    (hlogY₁_2pi : Real.log (Y₁ / (2 * π)) ≤ u / 2 - 4)
    (hlogY₂_2pi : Real.log (Y₂ / (2 * π)) ≤ u / 2 - 3 / 2)
    (hlogY₁_ub : Real.log Y₁ ≤ u / 2)
    (hlog_div_sx : u / sx ≤ u₀ / sx₀) (hlog_sq_div_sx : u ^ 2 / sx ≤ u₀ ^ 2 / sx₀) :
    let pi_lo : ℝ := 31415 / 10000
    let log3pi_hi : ℝ := 9 / 4
    let b2_const : ℝ := 2 * s12 * log3pi_hi / (4 * pi_lo)
    let b2_invu : ℝ := -2 * s12 * log3pi_hi / (4 * pi_lo) * (11 / 2) +
      2 * s12 * (4 * u₀ ^ 2 + 46 * u₀) / (Y1_lo_c * sx₀)
    2 * ((Real.sqrt x₁ + Real.sqrt x₂) * zetaZeroPowSumDiff 1 Y₁ Y₂) ≤
      (b2_const + b2_invu / u) * (sx * u) := by
  intro pi_lo log3pi_hi b2_const b2_invu
  have hY₁_pos : 0 < Y₁ := by linarith only [hY₁_ge10]
  have hY₂_pos : 0 < Y₂ := hY₁_pos.trans_le hY₁_le_Y₂
  have hpow1 := zetaZeroPowSumDiff_one_le hY₁_ge10 hY₁_le_Y₂
  have hdiff_log : Real.log (Y₂ / (2 * π)) - Real.log (Y₁ / (2 * π)) ≤ log3pi_hi := by
    have hrew : Real.log (Y₂ / (2 * π)) - Real.log (Y₁ / (2 * π)) = Real.log (Y₂ / Y₁) := by
      rw [← Real.log_div (div_pos hY₂_pos (by positivity)).ne' (div_pos hY₁_pos (by positivity)).ne']
      congr 1; field_simp [Real.pi_pos.ne']
    rw [hrew]
    exact (Real.log_le_log (div_pos hY₂_pos hY₁_pos) hY₂_div_Y₁_le).trans log_three_pi_lt.le
  have hdiff_nn : 0 ≤ Real.log (Y₂ / (2 * π)) - Real.log (Y₁ / (2 * π)) := by
    have hle := Real.log_le_log (div_pos hY₁_pos (by positivity))
      (div_le_div_of_nonneg_right hY₁_le_Y₂ (by positivity : (0 : ℝ) ≤ 2 * π))
    linarith only [hle]
  have hsum_log : Real.log (Y₂ / (2 * π)) + Real.log (Y₁ / (2 * π)) ≤ u - 11 / 2 := by
    linarith only [hlogY₂_2pi, hlogY₁_2pi]
  have hsum_nn : 0 ≤ Real.log (Y₂ / (2 * π)) + Real.log (Y₁ / (2 * π)) :=
    add_nonneg (Real.log_nonneg hY₂_2pi_ge1) (Real.log_nonneg hY₁_2pi_ge1)
  have hsq_diff :
      ((Real.log (Y₂ / (2 * π))) ^ 2 - (Real.log (Y₁ / (2 * π))) ^ 2) / (4 * π) ≤
        log3pi_hi * (u - 11 / 2) / (4 * pi_lo) := by
    have hfac : (Real.log (Y₂ / (2 * π))) ^ 2 - (Real.log (Y₁ / (2 * π))) ^ 2 =
        (Real.log (Y₂ / (2 * π)) - Real.log (Y₁ / (2 * π))) *
          (Real.log (Y₂ / (2 * π)) + Real.log (Y₁ / (2 * π))) := by ring
    have hnum_nn : 0 ≤ (Real.log (Y₂ / (2 * π))) ^ 2 - (Real.log (Y₁ / (2 * π))) ^ 2 := by
      rw [hfac]; exact mul_nonneg hdiff_nn hsum_nn
    have hnum : (Real.log (Y₂ / (2 * π))) ^ 2 - (Real.log (Y₁ / (2 * π))) ^ 2 ≤
        log3pi_hi * (u - 11 / 2) := by
      rw [hfac]
      exact mul_le_mul hdiff_log hsum_log hsum_nn (by norm_num [log3pi_hi])
    have hpi_lo_pos : 0 < pi_lo := by dsimp only [pi_lo]; norm_num
    have hpi_lo' : pi_lo ≤ π := hpi_lo
    exact div_le_div₀ (hnum_nn.trans hnum) hnum (by positivity) (by linarith only [hpi_lo'])
  have htail_1 : 2 * (4 * Real.log Y₁ + 21) / Y₁ + 4 * (1 / Y₁ - 1 / Y₂) ≤
      (4 * u + 46) / (Y1_lo_c * (sx / u)) := by
    have h46 : 2 * (4 * Real.log Y₁ + 21) / Y₁ + 4 * (1 / Y₁ - 1 / Y₂) ≤ (4 * u + 46) / Y₁ := by
      have h1 : 4 * (1 / Y₁ - 1 / Y₂) ≤ 4 / Y₁ := by
        have hpos : 0 ≤ 4 / Y₂ := by positivity
        linarith only [hpos, show 4 * (1 / Y₁ - 1 / Y₂) = 4 / Y₁ - 4 / Y₂ by ring]
      have h2 : 2 * (4 * Real.log Y₁ + 21) / Y₁ ≤ (4 * u + 42) / Y₁ :=
        div_le_div_of_nonneg_right (by linarith only [hlogY₁_ub]) hY₁_pos.le
      linarith only [h1, h2, show (4 * u + 42) / Y₁ + 4 / Y₁ = (4 * u + 46) / Y₁ by ring]
    exact h46.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hY₁_lo_sxu)
  have hS1_nn : 0 ≤ zetaZeroPowSumDiff 1 Y₁ Y₂ := by
    unfold zetaZeroPowSumDiff
    refine Finset.sum_nonneg fun ρ _ ↦ ?_
    split_ifs with h
    · exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (hY₁_pos.trans h.1).le 1)
    · exact le_rfl
  have hs₁₂_nn : 0 ≤ Real.sqrt x₁ + Real.sqrt x₂ := by positivity
  have hstep1 : 2 * ((Real.sqrt x₁ + Real.sqrt x₂) * zetaZeroPowSumDiff 1 Y₁ Y₂) ≤
      2 * (s12 * sx * (log3pi_hi * (u - 11 / 2) / (4 * pi_lo) +
        (4 * u + 46) / (Y1_lo_c * (sx / u)))) := by
    have hsum_bd : zetaZeroPowSumDiff 1 Y₁ Y₂ ≤
        log3pi_hi * (u - 11 / 2) / (4 * pi_lo) + (4 * u + 46) / (Y1_lo_c * (sx / u)) := by
      linarith only [hpow1, hsq_diff, htail_1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hs₁₂_ub hsum_bd hS1_nn (by positivity)) (by norm_num)
  have htail_2 : 2 * (s12 * sx * ((4 * u + 46) / (Y1_lo_c * (sx / u)))) ≤
      (2 * s12 * (4 * u₀ ^ 2 + 46 * u₀) / (Y1_lo_c * sx₀)) * sx := by
    have hsx_frac : sx * ((4 * u + 46) / (Y1_lo_c * (sx / u))) =
        (4 * u ^ 2 + 46 * u) / Y1_lo_c := by
      field_simp [hsx_pos.ne', hu_pos.ne', hY1_c_pos.ne']
    have hpoly_sx : (4 * u ^ 2 + 46 * u) / sx ≤ (4 * u₀ ^ 2 + 46 * u₀) / sx₀ := by
      calc (4 * u ^ 2 + 46 * u) / sx = 4 * (u ^ 2 / sx) + 46 * (u / sx) := by ring
        _ ≤ 4 * (u₀ ^ 2 / sx₀) + 46 * (u₀ / sx₀) := by gcongr
        _ = (4 * u₀ ^ 2 + 46 * u₀) / sx₀ := by ring
    have hmul := mul_le_mul_of_nonneg_left hpoly_sx hsx_pos.le
    rw [mul_div_cancel₀ _ hsx_pos.ne'] at hmul
    rw [mul_comm sx] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 * s12 / Y1_lo_c)
    linarith only [hmul2,
      show 2 * (s12 * sx * ((4 * u + 46) / (Y1_lo_c * (sx / u)))) =
        2 * s12 / Y1_lo_c * (4 * u ^ 2 + 46 * u) by rw [mul_assoc, hsx_frac]; ring,
      show 2 * s12 / Y1_lo_c * ((4 * u₀ ^ 2 + 46 * u₀) / sx₀ * sx) =
        (2 * s12 * (4 * u₀ ^ 2 + 46 * u₀) / (Y1_lo_c * sx₀)) * sx by ring]
  have heq : 2 * (s12 * sx * (log3pi_hi * (u - 11 / 2) / (4 * pi_lo))) +
      (2 * s12 * (4 * u₀ ^ 2 + 46 * u₀) / (Y1_lo_c * sx₀)) * sx =
      (b2_const + b2_invu / u) * (sx * u) := by
    dsimp only [b2_const, b2_invu]
    field_simp [hu_pos.ne']
    ring
  have hexpand :
      2 * (s12 * sx * (log3pi_hi * (u - 11 / 2) / (4 * pi_lo) + (4 * u + 46) / (Y1_lo_c * (sx / u)))) =
      2 * (s12 * sx * (log3pi_hi * (u - 11 / 2) / (4 * pi_lo))) +
        2 * (s12 * sx * ((4 * u + 46) / (Y1_lo_c * (sx / u)))) := by ring
  linarith only [hstep1, hexpand, htail_2, heq]

private lemma hann_band3_bound {α s12 L u₀ sx₀ sx u x₁ x₂ Y₂ T : ℝ}
    (hα_pos : 0 < α) (hs12_nn : 0 ≤ s12) (hL_pos : 0 < L) (hsx₀_pos : 0 < sx₀)
    (hsx_pos : 0 < sx) (hu_pos : 0 < u) (hpi_lo : (31415 / 10000 : ℝ) ≤ π)
    (hY₂_ge10 : 10 ≤ Y₂) (hY₂_eq : Y₂ = 3 * π / L) (hL_eq : L = α * u / sx)
    (hY₂_2pi_ge1 : 1 ≤ Y₂ / (2 * π))
    (hs₁₂_ub : Real.sqrt x₁ + Real.sqrt x₂ ≤ s12 * sx)
    (hlogY₂_2pi : Real.log (Y₂ / (2 * π)) ≤ u / 2 - 3 / 2)
    (hlogY₂_ub : Real.log Y₂ ≤ u / 2 + 1)
    (hlog_div_sx : u / sx ≤ u₀ / sx₀) (hlog_sq_div_sx : u ^ 2 / sx ≤ u₀ ^ 2 / sx₀) :
    let pi_lo : ℝ := 31415 / 10000
    let b3_const : ℝ := 2 * s12 * (4 / 135) / pi_lo ^ 2 * (3 / 2)
    let b3_invu : ℝ := -2 * s12 * (4 / 135) / pi_lo ^ 2 * (7 / 2) +
      2 * s12 * (8 / 15) / pi_lo * (α * (4 * u₀ ^ 2 + 51 * u₀) / (3 * pi_lo * sx₀))
    2 * ((Real.sqrt x₁ + Real.sqrt x₂) *
        ((8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * Y₂)) ^ 2)) *
        zetaZeroPowSumDiff 4 Y₂ (max Y₂ T)) ≤ (b3_const + b3_invu / u) * (sx * u) := by
  intro pi_lo b3_const b3_invu
  have hY₂_pos : 0 < Y₂ := by linarith only [hY₂_ge10]
  have hpow4 := zetaZeroPowSumDiff_four_tail_le hY₂_ge10 (le_max_left Y₂ T)
  have hLY2 : L * Y₂ = 3 * π := by rw [hY₂_eq]; field_simp [hL_pos.ne']
  have hfac_eq : (8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * Y₂)) ^ 2) =
      (8 / (15 * π)) * Y₂ ^ 3 := by
    rw [hLY2]
    have h1 : 2 * π / (3 * π) = (2 / 3 : ℝ) := by field_simp [Real.pi_pos.ne']
    rw [h1]
    have hL3 : (1 / L ^ 3) = Y₂ ^ 3 / (3 * π) ^ 3 := by
      rw [show L = 3 * π / Y₂ by rw [← hLY2]; field_simp [hY₂_pos.ne']]
      field_simp [Real.pi_pos.ne', hY₂_pos.ne']
    rw [div_pow, div_eq_mul_one_div (8 * π ^ 2) (L ^ 3), hL3]
    field_simp [Real.pi_pos.ne']
    ring
  have hfac_nn : 0 ≤ (8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * Y₂)) ^ 2) := by
    rw [hfac_eq]; positivity
  have hS4_nn : 0 ≤ zetaZeroPowSumDiff 4 Y₂ (max Y₂ T) := by
    unfold zetaZeroPowSumDiff
    refine Finset.sum_nonneg fun ρ _ ↦ ?_
    split_ifs with h
    · exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith only [hY₂_pos, h.1]) 4)
    · exact le_rfl
  have hmul_eq : ((8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * Y₂)) ^ 2)) *
      ((3 * Real.log (Y₂ / (2 * π)) + 1) / (18 * π * Y₂ ^ 3) +
        (8 * Real.log Y₂ + 43) / Y₂ ^ 4) =
      (4 / (135 * π ^ 2)) * (3 * Real.log (Y₂ / (2 * π)) + 1) +
        (8 / (15 * π)) * ((8 * Real.log Y₂ + 43) / Y₂) := by
    rw [hfac_eq]
    field_simp [Real.pi_pos.ne', hY₂_pos.ne']
    ring
  have hmain_3 : (4 / (135 * π ^ 2)) * (3 * Real.log (Y₂ / (2 * π)) + 1) ≤
      (4 / 135 / pi_lo ^ 2) * ((3 / 2) * u - 7 / 2) := by
    have h1 : 3 * Real.log (Y₂ / (2 * π)) + 1 ≤ (3 / 2) * u - 7 / 2 := by
      linarith only [hlogY₂_2pi]
    have h2 : 0 ≤ 3 * Real.log (Y₂ / (2 * π)) + 1 := by
      have := Real.log_nonneg hY₂_2pi_ge1; linarith only [this]
    have hpi_lo_pos : 0 < pi_lo := by dsimp only [pi_lo]; norm_num
    have hpi2 : 4 / (135 * π ^ 2) ≤ 4 / 135 / pi_lo ^ 2 := by
      rw [show (4 / 135 / pi_lo ^ 2 : ℝ) = 4 / (135 * pi_lo ^ 2) by ring]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpi_lo 2) (by norm_num))
    exact mul_le_mul hpi2 h1 h2 (by positivity)
  have hY₂_eq_sxu : Y₂ = (3 * π / α) * (sx / u) := by
    rw [hY₂_eq, hL_eq]; field_simp [hα_pos.ne', hu_pos.ne', hsx_pos.ne']
  have htail_3 : 2 * (s12 * sx * ((8 / (15 * π)) * ((8 * Real.log Y₂ + 43) / Y₂))) ≤
      (2 * s12 * (8 / 15) / pi_lo * (α * (4 * u₀ ^ 2 + 51 * u₀) / (3 * pi_lo * sx₀))) * sx := by
    have hpi_lo_pos : 0 < pi_lo := by dsimp only [pi_lo]; norm_num
    have hpi_lo' : pi_lo ≤ π := hpi_lo
    have hpi8 : 8 / (15 * π) ≤ (8 / 15) / pi_lo := by
      rw [show (8 / 15) / pi_lo = 8 / (15 * pi_lo) by ring]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hpi_lo'])
    have hlog_Y2_bd : (8 * Real.log Y₂ + 43) / Y₂ ≤
        (α * (4 * u + 51) / (3 * pi_lo)) * (u / sx) := by
      have hnum : 8 * Real.log Y₂ + 43 ≤ 4 * u + 51 := by linarith only [hlogY₂_ub]
      have hden : (3 * pi_lo / α) * (sx / u) ≤ Y₂ := by
        rw [hY₂_eq_sxu]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpi_lo' (by norm_num)) hα_pos.le)
          (div_nonneg hsx_pos.le hu_pos.le)
      calc (8 * Real.log Y₂ + 43) / Y₂
          ≤ (4 * u + 51) / ((3 * pi_lo / α) * (sx / u)) :=
            div_le_div₀ (by linarith only [hu_pos]) hnum (by positivity) hden
        _ = (α * (4 * u + 51) / (3 * pi_lo)) * (u / sx) := by
            field_simp [hα_pos.ne', hpi_lo_pos.ne', hu_pos.ne', hsx_pos.ne']
    have hsx_prod : sx * ((8 / (15 * π)) * ((8 * Real.log Y₂ + 43) / Y₂)) ≤
        (8 / 15) / pi_lo * (α * (4 * u ^ 2 + 51 * u) / (3 * pi_lo)) := by
      have hlogY2_bd_nn : 0 ≤ (8 * Real.log Y₂ + 43) / Y₂ :=
        div_nonneg (by linarith only [Real.log_nonneg (by linarith only [hY₂_ge10] : 1 ≤ Y₂)]) hY₂_pos.le
      have hpi8_nn : 0 ≤ (8 / 15) / pi_lo := by positivity
      calc sx * ((8 / (15 * π)) * ((8 * Real.log Y₂ + 43) / Y₂))
          ≤ sx * (((8 / 15) / pi_lo) * ((α * (4 * u + 51) / (3 * pi_lo)) * (u / sx))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hpi8 hlog_Y2_bd hlogY2_bd_nn hpi8_nn) hsx_pos.le
        _ = (8 / 15) / pi_lo * (α * (4 * u ^ 2 + 51 * u) / (3 * pi_lo)) := by
            field_simp [hsx_pos.ne']
    have hpoly_sx : (4 * u ^ 2 + 51 * u) / sx ≤ (4 * u₀ ^ 2 + 51 * u₀) / sx₀ := by
      calc (4 * u ^ 2 + 51 * u) / sx = 4 * (u ^ 2 / sx) + 51 * (u / sx) := by ring
        _ ≤ 4 * (u₀ ^ 2 / sx₀) + 51 * (u₀ / sx₀) := by gcongr
        _ = (4 * u₀ ^ 2 + 51 * u₀) / sx₀ := by ring
    have hmul := mul_le_mul_of_nonneg_left hpoly_sx hsx_pos.le
    rw [mul_div_cancel₀ _ hsx_pos.ne'] at hmul
    rw [mul_comm sx] at hmul
    calc 2 * (s12 * sx * ((8 / (15 * π)) * ((8 * Real.log Y₂ + 43) / Y₂)))
        = 2 * s12 * (sx * ((8 / (15 * π)) * ((8 * Real.log Y₂ + 43) / Y₂))) := by ring
      _ ≤ 2 * s12 * ((8 / 15) / pi_lo * (α * (4 * u ^ 2 + 51 * u) / (3 * pi_lo))) :=
          mul_le_mul_of_nonneg_left hsx_prod (by positivity)
      _ ≤ 2 * s12 * ((8 / 15) / pi_lo * (α * ((4 * u₀ ^ 2 + 51 * u₀) / sx₀ * sx) / (3 * pi_lo))) := by
          gcongr
      _ = (2 * s12 * (8 / 15) / pi_lo * (α * (4 * u₀ ^ 2 + 51 * u₀) / (3 * pi_lo * sx₀))) * sx := by
          ring
  have hstep1 : 2 * ((Real.sqrt x₁ + Real.sqrt x₂) *
        ((8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * Y₂)) ^ 2)) *
        zetaZeroPowSumDiff 4 Y₂ (max Y₂ T)) ≤
      2 * (s12 * sx * ((4 / 135 / pi_lo ^ 2) * ((3 / 2) * u - 7 / 2))) +
        2 * (s12 * sx * ((8 / (15 * π)) * ((8 * Real.log Y₂ + 43) / Y₂))) := by
    have h1 := mul_le_mul hs₁₂_ub (le_refl _) hfac_nn (by positivity)
    have h2 := mul_le_mul h1 hpow4 hS4_nn (by positivity)
    rw [mul_assoc (s12 * sx), hmul_eq] at h2
    have h3 : s12 * sx * ((4 / (135 * π ^ 2)) * (3 * Real.log (Y₂ / (2 * π)) + 1) +
          (8 / (15 * π)) * ((8 * Real.log Y₂ + 43) / Y₂)) ≤
        s12 * sx * ((4 / 135 / pi_lo ^ 2) * ((3 / 2) * u - 7 / 2)) +
          s12 * sx * ((8 / (15 * π)) * ((8 * Real.log Y₂ + 43) / Y₂)) := by
      have hm := mul_le_mul_of_nonneg_left hmain_3 (by positivity : 0 ≤ s12 * sx)
      have hsp : s12 * sx * ((4 / (135 * π ^ 2)) * (3 * Real.log (Y₂ / (2 * π)) + 1) +
            (8 / (15 * π)) * ((8 * Real.log Y₂ + 43) / Y₂)) =
          s12 * sx * ((4 / (135 * π ^ 2)) * (3 * Real.log (Y₂ / (2 * π)) + 1)) +
            s12 * sx * ((8 / (15 * π)) * ((8 * Real.log Y₂ + 43) / Y₂)) := by ring
      linarith only [hm, hsp]
    have h2' := mul_le_mul_of_nonneg_left (h2.trans h3) (by norm_num : (0 : ℝ) ≤ 2)
    have hmul_assoc : 2 * (s12 * sx * ((4 / 135 / pi_lo ^ 2) * ((3 / 2) * u - 7 / 2)) +
          s12 * sx * ((8 / (15 * π)) * ((8 * Real.log Y₂ + 43) / Y₂))) =
        2 * (s12 * sx * ((4 / 135 / pi_lo ^ 2) * ((3 / 2) * u - 7 / 2))) +
          2 * (s12 * sx * ((8 / (15 * π)) * ((8 * Real.log Y₂ + 43) / Y₂))) := by ring
    linarith only [h2', hmul_assoc]
  have heq : 2 * (s12 * sx * ((4 / 135 / pi_lo ^ 2) * ((3 / 2) * u - 7 / 2))) +
      (2 * s12 * (8 / 15) / pi_lo * (α * (4 * u₀ ^ 2 + 51 * u₀) / (3 * pi_lo * sx₀))) * sx =
      (b3_const + b3_invu / u) * (sx * u) := by
    dsimp only [b3_const, b3_invu]
    field_simp [hu_pos.ne']
    ring
  linarith only [hstep1, htail_3, heq]

private lemma hann_left_line_bound {L α u₀ sx₀ x sx u x₁ x₂ : ℝ}
    (hL_pos : 0 < L) (hL1 : L ≤ 1) (hα_pos : 0 < α) (hsx₀_pos : 0 < sx₀)
    (hu₀_pos : 0 < u₀) (hu₀_u : u₀ ≤ u)
    (hx_pos : 0 < x) (hsx_pos : 0 < sx) (hu_pos : 0 < u)
    (hsx_eq : sx = Real.sqrt x) (hu_eq : u = Real.log x) (hL_eq : L = α * u / sx)
    (hx₁_ge : x ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hsx_ge : sx₀ ≤ sx)
    (hlog_div_sx : u / sx ≤ u₀ / sx₀)
    (h4piL_sx : 4 * (31416 / 10000) / (α * u₀) + 2 / sx₀ ≤ sx₀) :
    let left_invu : ℝ := 2 * (u₀ ^ 2 + 29 * u₀ + 68) / sx₀ ^ 2
    hannLeftLineBoundSharp L x₁ + hannLeftLineBoundSharp L x₂ ≤ (left_invu / u) * (sx * u) := by
  intro left_invu
  set pi_hi : ℝ := 31416 / 10000
  have hpi_hi : π ≤ pi_hi := by dsimp only [pi_hi]; linarith only [Real.pi_lt_d4]
  have h4pi_lo : 1 ≤ 4 * π / L := by
    rw [one_le_div hL_pos]
    linarith only [Real.pi_gt_three, hL1]
  have h4pi_hi : 4 * π / L + 2 ≤ x := by
    have h4L : 4 * π / L = (4 * π / α) * (sx / u) := by
      rw [hL_eq]; field_simp [hα_pos.ne', hu_pos.ne', hsx_pos.ne']
    have h1 : 4 * π / L + 2 ≤ (4 * pi_hi / (α * u₀) + 2 / sx₀) * sx := by
      rw [h4L]
      have hstep1 : (4 * π / α) * (sx / u) ≤ (4 * pi_hi / (α * u₀)) * sx := by
        calc (4 * π / α) * (sx / u) ≤ (4 * pi_hi / α) * (sx / u₀) := by gcongr
          _ = (4 * pi_hi / (α * u₀)) * sx := by ring
      have hstep2 : (2 : ℝ) ≤ (2 / sx₀) * sx := by
        have hdiv : 1 ≤ sx / sx₀ := (one_le_div hsx₀_pos).mpr hsx_ge
        have hm := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 2)
        have heq2 : 2 * (sx / sx₀) = (2 / sx₀) * sx := by ring
        linarith only [hm, heq2]
      linarith only [hstep1, hstep2]
    have h2 : (4 * pi_hi / (α * u₀) + 2 / sx₀) * sx ≤ sx * sx := by
      have h3 : 4 * pi_hi / (α * u₀) + 2 / sx₀ ≤ sx :=
        (by simpa only [pi_hi] using h4piL_sx : 4 * pi_hi / (α * u₀) + 2 / sx₀ ≤ sx₀).trans hsx_ge
      exact mul_le_mul_of_nonneg_right h3 hsx_pos.le
    have hsx2 : sx * sx = x := by rw [hsx_eq, Real.mul_self_sqrt hx_pos.le]
    linarith only [h1, h2, hsx2]
  have hlog_4pi2 : Real.log (4 * π / L + 2) ≤ u := by
    rw [hu_eq]; exact Real.log_le_log (by positivity) h4pi_hi
  have hlog_4pi : Real.log (4 * π / L) ≤ u := by
    rw [hu_eq]; exact Real.log_le_log (by positivity) (by linarith only [h4pi_hi])
  have hlog_4pi2_nn : 0 ≤ Real.log (4 * π / L + 2) :=
    Real.log_nonneg (by linarith only [h4pi_lo])
  have hlog_4pi_nn : 0 ≤ Real.log (4 * π / L) := Real.log_nonneg h4pi_lo
  have hpoly : 40 + (Real.log (4 * π / L + 2) + 28) * (Real.log (4 * π / L) + 1) ≤
      u ^ 2 + 29 * u + 68 := by
    have h1 : (Real.log (4 * π / L + 2) + 28) * (Real.log (4 * π / L) + 1) ≤
        (u + 28) * (u + 1) := by gcongr
    linarith only [h1]
  have hbd_point : ∀ y : ℝ, x ≤ y → hannLeftLineBoundSharp L y ≤ sx⁻¹ * (u ^ 2 + 29 * u + 68) := by
    intro y hy
    rw [hannLeftLineBoundSharp_eq]
    have hy_rpow : y ^ (-(1 / 2 : ℝ)) ≤ sx⁻¹ := by
      rw [Real.rpow_neg (by linarith only [hx_pos, hy]), hsx_eq, Real.sqrt_eq_rpow]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos _) (Real.rpow_le_rpow hx_pos.le hy (by norm_num))
    exact mul_le_mul hy_rpow hpoly (by positivity) (by positivity)
  have hx₂_ge_x : x ≤ x₂ := hx₁_ge.trans hx₁₂
  have hsum : hannLeftLineBoundSharp L x₁ + hannLeftLineBoundSharp L x₂ ≤
      2 * ((u ^ 2 + 29 * u + 68) / sx) := by
    have h1 := hbd_point x₁ hx₁_ge
    have h2 := hbd_point x₂ hx₂_ge_x
    linarith only [h1, h2,
      show 2 * (sx⁻¹ * (u ^ 2 + 29 * u + 68)) = 2 * ((u ^ 2 + 29 * u + 68) / sx) by ring]
  have hx_eq : x = sx ^ 2 := by rw [hsx_eq, Real.sq_sqrt hx_pos.le]
  have hpoly_x : (u ^ 2 + 29 * u + 68) / sx ≤ (u₀ ^ 2 + 29 * u₀ + 68) / sx₀ ^ 2 * sx := by
    have hu_sx_nn : 0 ≤ u / sx := div_nonneg hu_pos.le hsx_pos.le
    have hu2_x : u ^ 2 / x ≤ u₀ ^ 2 / sx₀ ^ 2 := by
      rw [hx_eq, ← div_pow, ← div_pow]
      exact pow_le_pow_left₀ hu_sx_nn hlog_div_sx 2
    have hu_x : u / x ≤ u₀ / sx₀ ^ 2 := by
      rw [hx_eq]
      calc u / sx ^ 2 = (u / sx) / sx := by ring
        _ ≤ (u₀ / sx₀) / sx₀ := div_le_div₀ (div_nonneg hu₀_pos.le hsx₀_pos.le) hlog_div_sx hsx₀_pos hsx_ge
        _ = u₀ / sx₀ ^ 2 := by ring
    have hc_x : 68 / x ≤ 68 / sx₀ ^ 2 := by
      rw [hx_eq]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ hsx₀_pos.le hsx_ge 2)
    have hcomb : (u ^ 2 + 29 * u + 68) / x ≤ (u₀ ^ 2 + 29 * u₀ + 68) / sx₀ ^ 2 := by
      calc (u ^ 2 + 29 * u + 68) / x = u ^ 2 / x + 29 * (u / x) + 68 / x := by ring
        _ ≤ u₀ ^ 2 / sx₀ ^ 2 + 29 * (u₀ / sx₀ ^ 2) + 68 / sx₀ ^ 2 := by gcongr
        _ = (u₀ ^ 2 + 29 * u₀ + 68) / sx₀ ^ 2 := by ring
    have hmul := mul_le_mul_of_nonneg_right hcomb hsx_pos.le
    calc (u ^ 2 + 29 * u + 68) / sx = ((u ^ 2 + 29 * u + 68) / sx ^ 2) * sx := by
          field_simp [hsx_pos.ne']
      _ = ((u ^ 2 + 29 * u + 68) / x) * sx := by rw [← hx_eq]
      _ ≤ ((u₀ ^ 2 + 29 * u₀ + 68) / sx₀ ^ 2) * sx := hmul
  have heq : 2 * ((u₀ ^ 2 + 29 * u₀ + 68) / sx₀ ^ 2 * sx) = (left_invu / u) * (sx * u) := by
    dsimp only [left_invu]; field_simp [hu_pos.ne']
  have h2mul := mul_le_mul_of_nonneg_left hpoly_x (by norm_num : (0 : ℝ) ≤ 2)
  linarith only [hsum, h2mul, heq]

private lemma hann_assemble_theta_lt
    {L x x₁ x₂ sx u u₀ main_lo b1_c b1_i b2_c b2_i b3_c b3_i left_i pt_i : ℝ}
    (hL_pos : 0 < L) (hL1 : L ≤ 1) (hx_pos : 0 < x)
    (hx₁_ge1 : 1 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₁_eq : x₁ = x * Real.exp L)
    (hu₀ : 0 < u₀) (hu_ge : u₀ ≤ u) (hu_pos : 0 < u) (hsx_pos : 0 < sx)
    (hB_unif : ∀ T : ℝ, 1 ≤ T →
      zetaZeroDiffSum L x₁ x₂ T ≤
        ((b1_c + b2_c + b3_c + (b1_i + b2_i + b3_i) / u) * (sx * u)) / 2)
    (hleft : hannLeftLineBoundSharp L x₁ + hannLeftLineBoundSharp L x₂ ≤
      (left_i / u) * (sx * u))
    (hmain : main_lo * (sx * u) ≤ (x₂ - x₁) * (ExplicitPrimeAbundancy.hannLaplace L 1).re)
    (hpsi_sub : Chebyshev.psi x₂ - Chebyshev.theta x₂ ≤ (pt_i / u) * (sx * u))
    (hmarg : (b1_c + b2_c + b3_c) +
      max 0 (b1_i + b2_i + b3_i + left_i + pt_i) / u₀ < main_lo) :
    Chebyshev.theta x < Chebyshev.theta x₂ := by
  have hx₂_pos : 0 < x₂ := (one_pos.trans_le hx₁_ge1).trans_le hx₁₂
  have hexp_hann := hann_diff_explicit_formula_abs_le hL_pos hL1 hx₁_ge1 (hx₁_ge1.trans hx₁₂) hB_unif
  have hhann_lo : (x₂ - x₁) * (ExplicitPrimeAbundancy.hannLaplace L 1).re -
      (hannLeftLineBoundSharp L x₁ + hannLeftLineBoundSharp L x₂ +
        2 * (((b1_c + b2_c + b3_c + (b1_i + b2_i + b3_i) / u) * (sx * u)) / 2)) ≤
      hannPsi L x₂ - hannPsi L x₁ := by
    linarith only [(abs_le.mp hexp_hann).1]
  have h1 : hannPsi L x₂ - hannPsi L x₁ ≤ Chebyshev.psi x₂ - Chebyshev.psi x := by
    have hlo := psi_le_hannPsi_mul_exp hL_pos hx_pos
    have hhi := hannPsi_le_psi hL_pos hx₂_pos
    rw [hx₁_eq]
    linarith only [hlo, hhi]
  have h2 : Chebyshev.psi x₂ - Chebyshev.psi x ≤
      (Chebyshev.theta x₂ - Chebyshev.theta x) + (Chebyshev.psi x₂ - Chebyshev.theta x₂) := by
    linarith only [Chebyshev.theta_le_psi x]
  have hring1 :
      2 * (((b1_c + b2_c + b3_c + (b1_i + b2_i + b3_i) / u) * (sx * u)) / 2) =
        (b1_c + b2_c + b3_c) * (sx * u) + ((b1_i + b2_i + b3_i) / u) * (sx * u) := by ring
  have hring2 :
      (main_lo - ((b1_c + b2_c + b3_c) + (b1_i + b2_i + b3_i + left_i + pt_i) / u)) * (sx * u) =
        main_lo * (sx * u) -
          ((b1_c + b2_c + b3_c) * (sx * u) + ((b1_i + b2_i + b3_i) / u) * (sx * u) +
            (left_i / u) * (sx * u) + (pt_i / u) * (sx * u)) := by ring
  have htheta_diff :
      (main_lo - ((b1_c + b2_c + b3_c) + (b1_i + b2_i + b3_i + left_i + pt_i) / u)) * (sx * u) ≤
        Chebyshev.theta x₂ - Chebyshev.theta x := by
    linarith only [hhann_lo, hmain, hleft, hpsi_sub, h1, h2, hring1, hring2]
  have hinvu_bd : (b1_i + b2_i + b3_i + left_i + pt_i) / u ≤
      max 0 (b1_i + b2_i + b3_i + left_i + pt_i) / u₀ := by
    by_cases hnn : 0 ≤ b1_i + b2_i + b3_i + left_i + pt_i
    · rw [max_eq_right hnn]
      exact div_le_div_of_nonneg_left hnn hu₀ hu_ge
    · push Not at hnn
      rw [max_eq_left hnn.le, zero_div]
      exact div_nonpos_of_nonpos_of_nonneg hnn.le hu_pos.le
  have hpos_coeff : 0 < main_lo - ((b1_c + b2_c + b3_c) +
      (b1_i + b2_i + b3_i + left_i + pt_i) / u) := by
    linarith only [hmarg, hinvu_bd]
  have hprod_pos : 0 < (main_lo - ((b1_c + b2_c + b3_c) +
      (b1_i + b2_i + b3_i + left_i + pt_i) / u)) * (sx * u) :=
    mul_pos hpos_coeff (mul_pos hsx_pos hu_pos)
  linarith only [htheta_diff, hprod_pos]

/-! ### 2. Unified Three-Band Analytic Engine for `(x, x + C √x log x]` -/

private lemma exists_prime_Ioc_add_of_rh_hann_params (hRH : RiemannHypothesis)
    {C u₀ sx₀ L_max r_max : ℝ} (hC : 0 < C) (hu₀ : 14 ≤ u₀)
    (hsx₀_pos : 0 < sx₀) (_hsx₀_ge : 1000 ≤ sx₀)
    (hsx₀_le : sx₀ ≤ Real.sqrt (Real.exp u₀))
    (hx₀_750 : 750000 ≤ Real.exp u₀)
    (hL_ub : (C / 3) * u₀ / sx₀ ≤ L_max) (hL_max : L_max ≤ 1 / 100)
    (hr_ub : C * u₀ / sx₀ ≤ r_max) (_hr_max : r_max ≤ 3 / 100)
    (hY₁_min : 10 ≤ (2 / ((2 / 3) * C)) * (sx₀ / u₀))
    (hshift1 : (2 / (1 - L_max) / (C - (C / 3) / (1 - L_max))) /
        (2 * (31415 / 10000) * u₀) ≤ 1 / 55)
    (hshift2 : 3 / (2 * (C / 3) * u₀) ≤ 10 / 45)
    (hy1_sx : (2 / (1 - L_max) / (C - (C / 3) / (1 - L_max))) / u₀ ≤ 1)
    (hy2_sx : 3 * (31416 / 10000) / ((C / 3) * u₀) ≤ 27 / 10)
    (h4piL_sx : 4 * (31416 / 10000) / ((C / 3) * u₀) + 2 / sx₀ ≤ sx₀)
    (hmarg : hannMarginOk C u₀ sx₀ L_max r_max)
    {x : ℝ} (hx : Real.exp u₀ ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + C * Real.sqrt x * Real.log x := by
  have hx750 : 750000 ≤ x := hx₀_750.trans hx
  have hx_pos : 0 < x := by linarith
  have hx_ge1 : 1 ≤ x := by linarith
  set u : ℝ := Real.log x
  set sx : ℝ := Real.sqrt x
  have hu_ge : u₀ ≤ u := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hu_pos : 0 < u := by linarith
  have hsx_ge : sx₀ ≤ sx := hsx₀_le.trans (Real.sqrt_le_sqrt hx)
  have hsx_pos : 0 < sx := by linarith
  have hlog_div_sx : u / sx ≤ u₀ / sx₀ := log_div_sqrt_le (by linarith) hsx₀_pos hsx₀_le hx
  have hlog_sq_div_sx : u ^ 2 / sx ≤ u₀ ^ 2 / sx₀ :=
    log_sq_div_sqrt_le (by linarith) hsx₀_pos hsx₀_le hx
  set α : ℝ := C / 3
  have hα_pos : 0 < α := by positivity
  set L : ℝ := α * u / sx
  have hL_pos : 0 < L := by positivity
  have hL_le_max : L ≤ L_max := by
    calc L = α * (u / sx) := by ring
      _ ≤ α * (u₀ / sx₀) := mul_le_mul_of_nonneg_left hlog_div_sx hα_pos.le
      _ = α * u₀ / sx₀ := by ring
      _ ≤ L_max := hL_ub
  have hL_lt1 : L < 1 := by linarith
  have hL_max_lt1 : L_max < 1 := by linarith
  have hL1 : L ≤ 1 := hL_lt1.le
  set x₁ : ℝ := x * Real.exp L
  set x₂ : ℝ := x + C * sx * u
  have hx₁_ge : x ≤ x₁ := le_mul_of_one_le_right hx_pos.le (Real.one_le_exp hL_pos.le)
  have hx₁_pos : 0 < x₁ := by linarith
  have hx₁_ge1 : 1 ≤ x₁ := by linarith
  have hexpL_ub : Real.exp L ≤ 1 / (1 - L_max) := by
    refine (exp_le_one_div_one_sub hL_lt1).trans ?_
    exact one_div_le_one_div_of_le (sub_pos.mpr hL_max_lt1) (by linarith)
  have hexp_sub_ub : Real.exp L - 1 ≤ L / (1 - L_max) := by
    refine (exp_one_sub_le_div hL_pos.le hL_lt1).trans ?_
    exact div_le_div_of_nonneg_left hL_pos.le (sub_pos.mpr hL_max_lt1) (by linarith)
  have hexpL_ge : 1 + L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hx₁_ub : x₁ ≤ (1 / (1 - L_max)) * x := by
    dsimp only [x₁]; nlinarith
  have hgap_lo : (C - α * (1 / (1 - L_max))) * sx * u ≤ x₂ - x₁ := by
    have hxL_eq : x * L = α * sx * u := by
      have hsx2 : sx * sx = x := Real.mul_self_sqrt hx_pos.le
      calc x * L = (sx * sx) * (α * u / sx) := by rw [← hsx2]
        _ = α * sx * u := by field_simp [hsx_pos.ne']
    have hdiff : x₁ - x ≤ (α / (1 - L_max)) * sx * u := by
      dsimp only [x₁]
      calc x * Real.exp L - x = x * (Real.exp L - 1) := by ring
        _ ≤ x * (L / (1 - L_max)) := mul_le_mul_of_nonneg_left hexp_sub_ub hx_pos.le
        _ = (x * L) / (1 - L_max) := by ring
        _ = (α * sx * u) / (1 - L_max) := by rw [hxL_eq]
        _ = (α / (1 - L_max)) * sx * u := by ring
    dsimp only [x₂]
    linarith [show (C - α * (1 / (1 - L_max))) * sx * u = C * sx * u - (α / (1 - L_max)) * sx * u by ring]
  have hgap_hi : x₂ - x₁ ≤ (C - α) * sx * u := by
    have hxL_eq : x * L = α * sx * u := by
      have hsx2 : sx * sx = x := Real.mul_self_sqrt hx_pos.le
      calc x * L = (sx * sx) * (α * u / sx) := by rw [← hsx2]
        _ = α * sx * u := by field_simp [hsx_pos.ne']
    have hdiff : α * sx * u ≤ x₁ - x := by
      dsimp only [x₁]
      calc α * sx * u = x * L := hxL_eq.symm
        _ ≤ x * (Real.exp L - 1) := mul_le_mul_of_nonneg_left (by linarith) hx_pos.le
        _ = x * Real.exp L - x := by ring
    dsimp only [x₂]
    linarith [show (C - α) * sx * u = C * sx * u - α * sx * u by ring]
  have hc_gap_pos : 0 < C - α * (1 / (1 - L_max)) := by
    have hLmax_half : L_max ≤ 1 / 2 := by linarith
    have h1 : 1 / (1 - L_max) ≤ 2 := by
      rw [div_le_iff₀ (sub_pos.mpr hL_max_lt1)]; linarith
    have h2 : α * (1 / (1 - L_max)) ≤ (2 / 3) * C := by
      calc α * (1 / (1 - L_max)) ≤ α * 2 := mul_le_mul_of_nonneg_left h1 hα_pos.le
        _ = (2 / 3) * C := by dsimp only [α]; ring
    linarith
  have hx₁₂ : x₁ ≤ x₂ := by
    have hpos : 0 ≤ (C - α * (1 / (1 - L_max))) * sx * u := by positivity
    linarith
  have hx₂_pos : 0 < x₂ := lt_of_lt_of_le hx₁_pos hx₁₂
  have hx₂_750 : 750000 ≤ x₂ := le_trans hx750 (le_trans hx₁_ge hx₁₂)
  set r_val : ℝ := C * u / sx
  have hr_le : r_val ≤ r_max := by
    calc r_val = C * (u / sx) := by ring
      _ ≤ C * (u₀ / sx₀) := mul_le_mul_of_nonneg_left hlog_div_sx hC.le
      _ = C * u₀ / sx₀ := by ring
      _ ≤ r_max := hr_ub
  have hx₂_ratio : x₂ = x * (1 + r_val) := by
    have hsx2 : sx * sx = x := Real.mul_self_sqrt hx_pos.le
    dsimp only [x₂, r_val]
    calc x + C * sx * u = x + C * (sx * u) := by ring
      _ = x + C * u / sx * (sx * sx) := by field_simp [hsx_pos.ne']
      _ = x + C * u / sx * x := by rw [hsx2]
      _ = x * (1 + C * u / sx) := by ring
  have hsx₁_ub : Real.sqrt x₁ ≤ (1 / (1 - L_max / 2)) * sx := by
    have hhalf_lt1 : L / 2 < 1 := by linarith
    have hmax_half : L_max / 2 < 1 := by linarith
    have hexp_h : Real.exp (L / 2) ≤ 1 / (1 - L_max / 2) :=
      (exp_le_one_div_one_sub hhalf_lt1).trans
        (one_div_le_one_div_of_le (sub_pos.mpr hmax_half) (by linarith))
    calc Real.sqrt x₁ = sx * Real.sqrt (Real.exp L) := by
          dsimp only [x₁, sx]; rw [Real.sqrt_mul hx_pos.le]
      _ = sx * Real.exp (L / 2) := by rw [sqrt_exp_eq_exp_half]
      _ ≤ sx * (1 / (1 - L_max / 2)) := mul_le_mul_of_nonneg_left hexp_h hsx_pos.le
      _ = (1 / (1 - L_max / 2)) * sx := by ring
  have hsx₂_ub : Real.sqrt x₂ ≤ (1 + r_max / 2) * sx := by
    have hr_nn : 0 ≤ r_val := by positivity
    have hr_max_nn : 0 ≤ r_max := hr_nn.trans hr_le
    have hsq1 : Real.sqrt (1 + r_val) ≤ 1 + r_max / 2 := sqrt_one_add_le hr_nn hr_le hr_max_nn
    calc Real.sqrt x₂ = sx * Real.sqrt (1 + r_val) := by
          rw [hx₂_ratio, Real.sqrt_mul hx_pos.le]
      _ ≤ sx * (1 + r_max / 2) := mul_le_mul_of_nonneg_left hsq1 hsx_pos.le
      _ = (1 + r_max / 2) * sx := by ring
  have hs₁₂_ub : Real.sqrt x₁ + Real.sqrt x₂ ≤ (1 / (1 - L_max / 2) + (1 + r_max / 2)) * sx := by
    linarith
  set Y₁ : ℝ := 2 * x₁ / (x₂ - x₁)
  set Y₂ : ℝ := 3 * π / L
  have hx₂₁_pos : 0 < x₂ - x₁ := by
    have hpos : 0 < (C - α * (1 / (1 - L_max))) * sx * u := by positivity
    linarith
  have hY₁_lo_sxu : (2 / (C - α)) * (sx / u) ≤ Y₁ := by
    have hcga_pos : 0 < C - α := by dsimp only [α]; linarith
    have hsx2 : sx * sx = x := Real.mul_self_sqrt hx_pos.le
    calc (2 / (C - α)) * (sx / u)
        = 2 * (sx * sx) / ((C - α) * sx * u) := by field_simp [hsx_pos.ne', hu_pos.ne', hcga_pos.ne']
      _ = 2 * x / ((C - α) * sx * u) := by rw [hsx2]
      _ ≤ 2 * x₁ / (x₂ - x₁) :=
          div_le_div₀ (by positivity) (by linarith) hx₂₁_pos hgap_hi
  have hY₁_hi_sxu : Y₁ ≤ (2 * (1 / (1 - L_max)) / (C - α * (1 / (1 - L_max)))) * (sx / u) := by
    have hsx2 : sx * sx = x := Real.mul_self_sqrt hx_pos.le
    have hx₁_num : 2 * x₁ ≤ 2 * ((1 / (1 - L_max)) * x) := by linarith only [hx₁_ub]
    calc Y₁ = 2 * x₁ / (x₂ - x₁) := rfl
      _ ≤ 2 * ((1 / (1 - L_max)) * x) / ((C - α * (1 / (1 - L_max))) * sx * u) :=
          div_le_div₀ (by positivity) hx₁_num (by positivity) hgap_lo
      _ = 2 * ((1 / (1 - L_max)) * (sx * sx)) / ((C - α * (1 / (1 - L_max))) * sx * u) := by
          rw [hsx2]
      _ = (2 * (1 / (1 - L_max)) / (C - α * (1 / (1 - L_max)))) * (sx / u) := by
          field_simp [hsx_pos.ne', hu_pos.ne', hc_gap_pos.ne']
  have hY₁_ge10 : 10 ≤ Y₁ := by
    have hcga_eq : C - α = (2 / 3) * C := by dsimp only [α]; ring
    have hsxu_ge : sx₀ / u₀ ≤ sx / u := by
      have hlog_cross : u * sx₀ ≤ u₀ * sx := (div_le_div_iff₀ hsx_pos hsx₀_pos).mp hlog_div_sx
      rw [div_le_div_iff₀ (by linarith only [hu₀]) hu_pos]
      linarith only [hlog_cross]
    have hlo : (2 / ((2 / 3) * C)) * (sx₀ / u₀) ≤ (2 / (C - α)) * (sx / u) := by
      rw [hcga_eq]; gcongr
    exact (hY₁_min.trans hlo).trans hY₁_lo_sxu
  have hY₁_pos : 0 < Y₁ := by linarith only [hY₁_ge10]
  have hY₂_eq_sxu : Y₂ = (3 * π / α) * (sx / u) := by
    dsimp only [Y₂, L]; field_simp [hα_pos.ne', hu_pos.ne', hsx_pos.ne']
  have hY₂_div_Y₁_le : Y₂ / Y₁ ≤ 3 * π := by
    have hcga_eq : C - α = 2 * α := by dsimp only [α]; ring
    have hlo : (1 / α) * (sx / u) ≤ Y₁ := by
      calc (1 / α) * (sx / u) = (2 / (2 * α)) * (sx / u) := by field_simp [hα_pos.ne']
        _ = (2 / (C - α)) * (sx / u) := by rw [hcga_eq]
        _ ≤ Y₁ := hY₁_lo_sxu
    rw [div_le_iff₀ hY₁_pos, hY₂_eq_sxu]
    calc (3 * π / α) * (sx / u) = (3 * π) * ((1 / α) * (sx / u)) := by ring
      _ ≤ (3 * π) * Y₁ := mul_le_mul_of_nonneg_left hlo (by positivity)
  have hY₁_le_Y₂ : Y₁ ≤ Y₂ := by
    have hratio : 2 * (1 / (1 - L_max)) / (C - α * (1 / (1 - L_max))) ≤ 3 * π / α := by
      have h1sub : 1 / (1 - L_max) ≤ 2 := by
        rw [div_le_iff₀ (sub_pos.mpr hL_max_lt1)]; linarith only [hL_max]
      have hα_mul : α * (1 / (1 - L_max)) ≤ (2 / 3) * C := by
        have hm := mul_le_mul_of_nonneg_left h1sub hα_pos.le
        have heq2 : α * 2 = (2 / 3) * C := by dsimp only [α]; ring
        linarith only [hm, heq2]
      have hc1 : 2 * (1 / (1 - L_max)) / (C - α * (1 / (1 - L_max))) ≤ 4 / (C / 3) := by
        have hnum : 2 * (1 / (1 - L_max)) ≤ 4 := by linarith only [h1sub]
        have hden : C / 3 ≤ C - α * (1 / (1 - L_max)) := by linarith only [hα_mul]
        exact div_le_div₀ (by norm_num) hnum (by positivity) hden
      have hpi : 4 / α ≤ 3 * π / α :=
        div_le_div_of_nonneg_right (by linarith only [Real.pi_gt_three]) hα_pos.le
      exact hc1.trans (by dsimp only [α]; exact hpi)
    rw [hY₂_eq_sxu]
    exact hY₁_hi_sxu.trans (mul_le_mul_of_nonneg_right hratio (by positivity))
  have hω : 2 * π / L < Y₂ := by
    dsimp only [Y₂]
    exact div_lt_div_of_pos_right (by linarith only [Real.pi_pos]) hL_pos
  have hpi_lo : (31415 / 10000 : ℝ) ≤ π := by linarith only [Real.pi_gt_d4]
  have hpi_hi : π ≤ (31416 / 10000 : ℝ) := by linarith only [Real.pi_lt_d4]
  have hY₁_2pi_ge1 : 1 ≤ Y₁ / (2 * π) := by
    rw [one_le_div (by positivity)]
    linarith only [Real.pi_lt_d4, hY₁_ge10]
  have hY₂_2pi_ge1 : 1 ≤ Y₂ / (2 * π) :=
    hY₁_2pi_ge1.trans (div_le_div_of_nonneg_right hY₁_le_Y₂ (by positivity))
  have hlog_sx : Real.log sx = u / 2 := by
    dsimp only [sx, u]
    rw [Real.sqrt_eq_rpow, Real.log_rpow hx_pos]
    ring
  -- Log shifts for Y₁ and Y₂
  have hlogY₁_2pi : Real.log (Y₁ / (2 * π)) ≤ u / 2 - 4 := by
    have h1 : Y₁ / (2 * π) ≤ sx * (Real.exp 4)⁻¹ := by
      have hnum : Y₁ / (2 * π) ≤
          ((2 * (1 / (1 - L_max)) / (C - α * (1 / (1 - L_max)))) / (2 * (31415 / 10000) * u₀)) * sx := by
        calc Y₁ / (2 * π) ≤ Y₁ / (2 * (31415 / 10000)) :=
              div_le_div_of_nonneg_left hY₁_pos.le (by positivity) (by linarith only [hpi_lo])
          _ ≤ ((2 * (1 / (1 - L_max)) / (C - α * (1 / (1 - L_max)))) * (sx / u)) /
                (2 * (31415 / 10000)) :=
              div_le_div_of_nonneg_right hY₁_hi_sxu (by positivity)
          _ ≤ ((2 * (1 / (1 - L_max)) / (C - α * (1 / (1 - L_max)))) * (sx / u₀)) /
                (2 * (31415 / 10000)) := by gcongr
          _ = ((2 * (1 / (1 - L_max)) / (C - α * (1 / (1 - L_max)))) /
                (2 * (31415 / 10000) * u₀)) * sx := by ring
      have hinv55 : (1 / 55 : ℝ) ≤ (Real.exp 4)⁻¹ := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos 4) exp_4_lt.le
      calc Y₁ / (2 * π) ≤ (1 / 55 : ℝ) * sx :=
            hnum.trans (mul_le_mul_of_nonneg_right
              (by simpa only [α, one_div, div_eq_mul_inv, one_mul] using hshift1) hsx_pos.le)
        _ ≤ (Real.exp 4)⁻¹ * sx := mul_le_mul_of_nonneg_right hinv55 hsx_pos.le
        _ = sx * (Real.exp 4)⁻¹ := by ring
    have hlog := Real.log_le_log (div_pos hY₁_pos (by positivity)) h1
    rw [Real.log_mul hsx_pos.ne' (inv_ne_zero (Real.exp_pos 4).ne'), Real.log_inv, Real.log_exp,
      hlog_sx] at hlog
    linarith only [hlog]
  have hlogY₂_2pi : Real.log (Y₂ / (2 * π)) ≤ u / 2 - 3 / 2 := by
    have h1 : Y₂ / (2 * π) ≤ sx * (Real.exp (3 / 2 : ℝ))⁻¹ := by
      have hY₂_2pi : Y₂ / (2 * π) = (3 / (2 * α)) * (sx / u) := by
        rw [hY₂_eq_sxu]; field_simp [Real.pi_pos.ne', hα_pos.ne']
      have hnum : Y₂ / (2 * π) ≤ (3 / (2 * α * u₀)) * sx := by
        rw [hY₂_2pi]
        calc (3 / (2 * α)) * (sx / u) ≤ (3 / (2 * α)) * (sx / u₀) := by gcongr
          _ = (3 / (2 * α * u₀)) * sx := by ring
      have hinv45 : (10 / 45 : ℝ) ≤ (Real.exp (3 / 2 : ℝ))⁻¹ := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos _)]
        linarith only [exp_three_halves_lt]
      calc Y₂ / (2 * π) ≤ (10 / 45 : ℝ) * sx :=
            hnum.trans (mul_le_mul_of_nonneg_right (by simpa only [α] using hshift2) hsx_pos.le)
        _ ≤ (Real.exp (3 / 2 : ℝ))⁻¹ * sx := mul_le_mul_of_nonneg_right hinv45 hsx_pos.le
        _ = sx * (Real.exp (3 / 2 : ℝ))⁻¹ := by ring
    have hlog := Real.log_le_log (div_pos (hY₁_pos.trans_le hY₁_le_Y₂) (by positivity)) h1
    rw [Real.log_mul hsx_pos.ne' (inv_ne_zero (Real.exp_pos _).ne'), Real.log_inv, Real.log_exp,
      hlog_sx] at hlog
    linarith only [hlog]
  have hlogY₁_ub : Real.log Y₁ ≤ u / 2 := by
    have h1 : Y₁ ≤ sx := by
      calc Y₁ ≤ (2 * (1 / (1 - L_max)) / (C - α * (1 / (1 - L_max)))) * (sx / u) := hY₁_hi_sxu
        _ ≤ (2 * (1 / (1 - L_max)) / (C - α * (1 / (1 - L_max)))) * (sx / u₀) := by gcongr
        _ = ((2 * (1 / (1 - L_max)) / (C - α * (1 / (1 - L_max)))) / u₀) * sx := by ring
        _ ≤ 1 * sx :=
            mul_le_mul_of_nonneg_right
              (by simpa only [α, one_div, div_eq_mul_inv, one_mul] using hy1_sx) hsx_pos.le
        _ = sx := one_mul sx
    have hlog := Real.log_le_log hY₁_pos h1
    rwa [hlog_sx] at hlog
  have hlogY₂_ub : Real.log Y₂ ≤ u / 2 + 1 := by
    have he27 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h1 : Y₂ ≤ Real.exp 1 * sx := by
      rw [hY₂_eq_sxu]
      calc (3 * π / α) * (sx / u) ≤ (3 * (31416 / 10000) / α) * (sx / u₀) := by gcongr
        _ = (3 * (31416 / 10000) / (α * u₀)) * sx := by ring
        _ ≤ (27 / 10 : ℝ) * sx := mul_le_mul_of_nonneg_right hy2_sx hsx_pos.le
        _ ≤ Real.exp 1 * sx := mul_le_mul_of_nonneg_right he27 hsx_pos.le
    have hlog := Real.log_le_log (hY₁_pos.trans_le hY₁_le_Y₂) h1
    rw [Real.log_mul (Real.exp_pos 1).ne' hsx_pos.ne', Real.log_exp, hlog_sx] at hlog
    linarith only [hlog]
  -- Assemble exact rational bands matching `hmarg` via `HannBandCoeffs`
  set c : HannBandCoeffs := mkHannCoeffs C u₀ sx₀ L_max r_max
  have hb1 : 2 * (((x₂ - x₁) / Real.sqrt x₁) * (ExplicitPrimeAbundancy.zetaZeroCount Y₁ : ℝ)) ≤
      (c.b1_const + c.b1_invu / u) * (sx * u) := by
    dsimp only [c, mkHannCoeffs]
    have hcga_nn : 0 ≤ C - C / 3 := by linarith only [hC]
    have hY1_c_nn : 0 ≤ 2 * (1 / (1 - L_max)) / (C - C / 3 * (1 / (1 - L_max))) := by
      have hden : 0 < 1 - L_max := sub_pos.mpr hL_max_lt1
      have hcgp : 0 < C - C / 3 * (1 / (1 - L_max)) := hc_gap_pos
      positivity
    have hpref : (x₂ - x₁) / Real.sqrt x₁ ≤ (C - C / 3) * u := by
      have hsq : sx ≤ Real.sqrt x₁ := Real.sqrt_le_sqrt hx₁_ge
      calc (x₂ - x₁) / Real.sqrt x₁ ≤ ((C - α) * sx * u) / sx :=
            div_le_div₀ (by positivity) hgap_hi hsx_pos hsq
        _ = (C - C / 3) * u := by dsimp only [α]; field_simp [hsx_pos.ne']
    exact hann_band1_bound hcga_nn hY1_c_nn hsx₀_pos hsx_pos hu_pos
      (by linarith only [hu₀, hu_ge]) hpi_lo hY₁_ge10 hY₁_2pi_ge1
      (by dsimp only [α] at hY₁_hi_sxu; exact hY₁_hi_sxu)
      hlogY₁_2pi hlogY₁_ub hpref hlog_div_sx hlog_sq_div_sx
  have hb2 : 2 * ((Real.sqrt x₁ + Real.sqrt x₂) * zetaZeroPowSumDiff 1 Y₁ Y₂) ≤
      (c.b2_const + c.b2_invu / u) * (sx * u) := by
    dsimp only [c, mkHannCoeffs]
    have hs12_nn : 0 ≤ 1 / (1 - L_max / 2) + (1 + r_max / 2) := by
      have hden : 0 < 1 - L_max / 2 := by linarith only [hL_max_lt1]
      have hr : 0 ≤ r_max := (by positivity : 0 ≤ C * u₀ / sx₀).trans hr_ub
      positivity
    have hY1_c_pos : 0 < 2 / (C - C / 3) := div_pos two_pos (by linarith only [hC])
    exact hann_band2_bound hs12_nn hY1_c_pos hsx₀_pos hsx_pos hu_pos hpi_lo
      hY₁_ge10 hY₁_le_Y₂ hY₁_2pi_ge1 hY₂_2pi_ge1 hY₂_div_Y₁_le
      (by dsimp only [α] at hY₁_lo_sxu; exact hY₁_lo_sxu)
      hs₁₂_ub hlogY₁_2pi hlogY₂_2pi hlogY₁_ub hlog_div_sx hlog_sq_div_sx
  have hb3 : ∀ T : ℝ, 2 * ((Real.sqrt x₁ + Real.sqrt x₂) *
        ((8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * Y₂)) ^ 2)) *
        zetaZeroPowSumDiff 4 Y₂ (max Y₂ T)) ≤ (c.b3_const + c.b3_invu / u) * (sx * u) := by
    intro T
    dsimp only [c, mkHannCoeffs]
    have hs12_nn : 0 ≤ 1 / (1 - L_max / 2) + (1 + r_max / 2) := by
      have hden : 0 < 1 - L_max / 2 := by linarith only [hL_max_lt1]
      have hr : 0 ≤ r_max := (by positivity : 0 ≤ C * u₀ / sx₀).trans hr_ub
      positivity
    exact hann_band3_bound hα_pos hs12_nn hL_pos hsx₀_pos hsx_pos hu_pos hpi_lo
      (hY₁_ge10.trans hY₁_le_Y₂) rfl rfl hY₂_2pi_ge1 hs₁₂_ub
      hlogY₂_2pi hlogY₂_ub hlog_div_sx hlog_sq_div_sx
  have hB_unif : ∀ T : ℝ, 1 ≤ T →
      zetaZeroDiffSum L x₁ x₂ T ≤
        ((c.b1_const + c.b2_const + c.b3_const + (c.b1_invu + c.b2_invu + c.b3_invu) / u) *
          (sx * u)) / 2 := by
    intro T _
    have h3b := zetaZeroDiffSum_le_three_bands_of_rh hRH hL_pos hx₁_ge1 hx₁₂ hY₁_ge10 hY₁_le_Y₂ hω (T := T)
    dsimp only at h3b
    have h3 := hb3 T
    have hadd_split :
        ((c.b1_const + c.b2_const + c.b3_const + (c.b1_invu + c.b2_invu + c.b3_invu) / u) *
            (sx * u)) =
          (c.b1_const + c.b1_invu / u) * (sx * u) + (c.b2_const + c.b2_invu / u) * (sx * u) +
          (c.b3_const + c.b3_invu / u) * (sx * u) := by ring
    linarith only [h3b, hb1, hb2, h3, hadd_split]
  have hleft : hannLeftLineBoundSharp L x₁ + hannLeftLineBoundSharp L x₂ ≤
      (c.left_invu / u) * (sx * u) := by
    dsimp only [c, mkHannCoeffs]
    exact hann_left_line_bound hL_pos hL1 hα_pos hsx₀_pos (by linarith only [hu₀]) hu_ge
      hx_pos hsx_pos hu_pos rfl rfl rfl hx₁_ge hx₁₂ hsx_ge hlog_div_sx h4piL_sx
  have hΦ_lo : 1 - L_max / 2 ≤ (ExplicitPrimeAbundancy.hannLaplace L 1).re := by
    have h1 := ExplicitPrimeAbundancy.one_sub_hannLaplace_one_re_le hL_pos
    linarith only [h1, hL_le_max]
  have hmain_term : c.main_lo * (sx * u) ≤ (x₂ - x₁) * (ExplicitPrimeAbundancy.hannLaplace L 1).re := by
    have h1 : c.main_lo * (sx * u) ≤ (x₂ - x₁) * (1 - L_max / 2) := by
      dsimp only [c, mkHannCoeffs]
      have hden_nn : 0 ≤ 1 - L_max / 2 := by linarith only [hL_max_lt1]
      have hgap_lo' : (C - α * (1 / (1 - L_max))) * (sx * u) ≤ x₂ - x₁ := by
        linarith only [hgap_lo,
          show (C - α * (1 / (1 - L_max))) * (sx * u) = (C - α * (1 / (1 - L_max))) * sx * u by ring]
      rw [mul_assoc (C - C / 3 * (1 / (1 - L_max))), mul_comm (1 - L_max / 2), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by dsimp only [α] at hgap_lo'; exact hgap_lo') hden_nn
    exact h1.trans (mul_le_mul_of_nonneg_left hΦ_lo hx₂₁_pos.le)
  have hpsi_sub : Chebyshev.psi x₂ - Chebyshev.theta x₂ ≤ (c.pt_invu / u) * (sx * u) := by
    have hdiff := ExplicitPrimeAbundancy.psi_sub_theta_le_two_point_two_sqrt hx₂_750
    have heq : (c.pt_invu / u) * (sx * u) = (22 / 10) * ((1 + r_max / 2) * sx) := by
      dsimp only [c, mkHannCoeffs]; field_simp [hu_pos.ne']
    rw [heq]
    exact hdiff.trans (mul_le_mul_of_nonneg_left hsx₂_ub (by norm_num))
  have hmarg' : (c.b1_const + c.b2_const + c.b3_const) +
      max 0 (c.b1_invu + c.b2_invu + c.b3_invu + c.left_invu + c.pt_invu) / u₀ < c.main_lo :=
    hmarg
  have htheta_lt : Chebyshev.theta x < Chebyshev.theta x₂ :=
    hann_assemble_theta_lt hL_pos hL1 hx_pos hx₁_ge1 hx₁₂ rfl (by linarith only [hu₀]) hu_ge
      hu_pos hsx_pos hB_unif hleft hmain_term hpsi_sub hmarg'
  obtain ⟨p, hp, hxp, hpx₂⟩ := Chebyshev.exists_prime_Ioc_floor_of_theta_lt htheta_lt
  exact ⟨p, hp, hxp, hpx₂⟩

private lemma exists_prime_Ioc_add_two_sqrt_log_of_rh_large (hRH : RiemannHypothesis)
    {x : ℝ} (hx : Real.exp 14 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + 2 * Real.sqrt x * Real.log x := by
  have hsx14 : (1046 : ℝ) ≤ Real.sqrt (Real.exp 14) := by
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1046)] using Real.sqrt_le_sqrt exp_14_gt
  have hx750 : (750000 : ℝ) ≤ Real.exp 14 := (by norm_num : (750000 : ℝ) ≤ 1046 ^ 2).trans exp_14_gt
  exact exists_prime_Ioc_add_of_rh_hann_params hRH
    (C := 2) (u₀ := 14) (sx₀ := 1046) (L_max := 1 / 100) (r_max := 3 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsx14 hx750
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold hannMarginOk mkHannCoeffs; dsimp only; norm_num) hx

/-- **Sharper conditional Cramér bound for $x \ge e^{20}$**: assuming `RiemannHypothesis`, for every
real $x \ge e^{20}$ there exists a prime $p$ with $x < p \le x + \frac{8}{5} \sqrt{x} \log x$. -/
theorem exists_prime_Ioc_add_eight_fifths_sqrt_log_of_rh (hRH : RiemannHypothesis)
    {x : ℝ} (hx : Real.exp 20 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + (8 / 5 : ℝ) * Real.sqrt x * Real.log x := by
  have hsx20 : (20589 : ℝ) ≤ Real.sqrt (Real.exp 20) := by
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20589)] using Real.sqrt_le_sqrt exp_20_gt
  have hx750 : (750000 : ℝ) ≤ Real.exp 20 := (by norm_num : (750000 : ℝ) ≤ 20589 ^ 2).trans exp_20_gt
  exact exists_prime_Ioc_add_of_rh_hann_params hRH
    (C := 8 / 5) (u₀ := 20) (sx₀ := 20589) (L_max := 1 / 1000) (r_max := 2 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsx20 hx750
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold hannMarginOk mkHannCoeffs; dsimp only; norm_num) hx

/-! ### 3. Certified 106-Prime Cramér Ladder on `[2, 1_220_839]` -/

private def IsCramerLadder : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | a, b, [] => b ≤ a
  | a, b, (p, k) :: rest =>
      p.Prime ∧ a < p ∧ 2 ^ k ≤ a ∧ 2500 * (p - a) ^ 2 ≤ a * (69 * k) ^ 2 ∧
        IsCramerLadder p b rest

private lemma exists_prime_of_isCramerLadder :
    ∀ {a b : ℕ} {L : List (ℕ × ℕ)}, IsCramerLadder a b L →
      ∀ {x : ℝ}, (a : ℝ) ≤ x → x < (b : ℝ) →
        ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + 2 * Real.sqrt x * Real.log x
  | a, b, [], h, x, hax, hxb => by
      have hba : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
      linarith
  | a, b, (p, k) :: rest, ⟨hp, hap, h2k, hsq, hrest⟩, x, hax, hxb => by
      by_cases hxp : x < (p : ℝ)
      · have ha_pos : (0 : ℝ) < (a : ℝ) := by
          have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          have ha1 : 1 ≤ a := h2k_pos.trans h2k
          exact_mod_cast ha1
        have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hax
        have hpa : ((p - a : ℕ) : ℝ) = (p : ℝ) - (a : ℝ) := by
          rw [Nat.cast_sub hap.le]
        have hsqR : (50 * ((p : ℝ) - (a : ℝ))) ^ 2 ≤ (Real.sqrt (a : ℝ) * (69 * (k : ℝ))) ^ 2 := by
          have hnat : ((2500 * (p - a) ^ 2 : ℕ) : ℝ) ≤ ((a * (69 * k) ^ 2 : ℕ) : ℝ) :=
            Nat.cast_le.mpr hsq
          push_cast [Nat.cast_sub hap.le] at hnat
          calc (50 * ((p : ℝ) - (a : ℝ))) ^ 2 = 2500 * ((p : ℝ) - (a : ℝ)) ^ 2 := by ring
            _ ≤ (a : ℝ) * (69 * (k : ℝ)) ^ 2 := hnat
            _ = (Real.sqrt (a : ℝ)) ^ 2 * (69 * (k : ℝ)) ^ 2 := by rw [Real.sq_sqrt ha_pos.le]
            _ = (Real.sqrt (a : ℝ) * (69 * (k : ℝ))) ^ 2 := by ring
        have hlin : 50 * ((p : ℝ) - (a : ℝ)) ≤ Real.sqrt (a : ℝ) * (69 * (k : ℝ)) := by
          have hr_nn : 0 ≤ Real.sqrt (a : ℝ) * (69 * (k : ℝ)) := by positivity
          nlinarith [sq_nonneg (50 * ((p : ℝ) - (a : ℝ)) - Real.sqrt (a : ℝ) * (69 * (k : ℝ)))]
        have hlog_ge : (69 / 100 : ℝ) * (k : ℝ) ≤ Real.log x := by
          have h2kR : ((2 : ℝ) ^ k) ≤ (a : ℝ) := by exact_mod_cast h2k
          have hpow : (2 : ℝ) ^ k ≤ x := h2kR.trans hax
          have hlog1 : (k : ℝ) * Real.log 2 ≤ Real.log x := by
            have hl := Real.log_le_log (pow_pos two_pos k) hpow
            rwa [Real.log_pow] at hl
          have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          calc (69 / 100 : ℝ) * (k : ℝ) = (k : ℝ) * (69 / 100 : ℝ) := by ring
            _ ≤ (k : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2 hk_nn
            _ ≤ Real.log x := hlog1
        have hsqrt_le : Real.sqrt (a : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hax
        have ha1 : (1 : ℝ) ≤ (a : ℝ) := by
          exact_mod_cast (Nat.one_le_pow k 2 (by decide)).trans h2k
        have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (ha1.trans hax)
        have hdiff : (p : ℝ) - (a : ℝ) ≤ 2 * Real.sqrt x * Real.log x := by
          calc (p : ℝ) - (a : ℝ) ≤ 2 * Real.sqrt (a : ℝ) * ((69 / 100 : ℝ) * (k : ℝ)) := by linarith
            _ ≤ 2 * Real.sqrt x * Real.log x := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) hlog_ge
                  (by positivity) (by positivity)
        exact ⟨p, hp, hxp, by linarith⟩
      · exact exists_prime_of_isCramerLadder hrest (le_of_not_gt hxp) hxb

private lemma cramer_chunk_1 :
    IsCramerLadder 2 24943
      [(3, 1), (5, 1), (11, 2), (23, 3), (47, 4), (89, 5), (167, 6), (283, 7), (467, 8),
       (701, 8), (1021, 9), (1409, 9), (1913, 10), (2503, 10), (3259, 11), (4111, 11),
       (5171, 12), (6361, 12), (7681, 12), (9127, 12), (10837, 13), (12703, 13), (14723, 13),
       (16889, 13), (19391, 14), (22079, 14), (24943, 14)] := by
  simp only [IsCramerLadder]
  norm_num

private lemma cramer_chunk_2 :
    IsCramerLadder 24943 198769
      [(27983, 14), (31193, 14), (34603, 14), (38453, 15), (42509, 15), (46771, 15),
       (51241, 15), (55921, 15), (60811, 15), (65899, 15), (71563, 16), (77447, 16),
       (83591, 16), (89963, 16), (96581, 16), (103423, 16), (110503, 16), (117841, 16),
       (125407, 16), (133213, 16), (141773, 17), (150589, 17), (159683, 17), (169049, 17),
       (178693, 17), (188609, 17), (198769, 17)] := by
  simp only [IsCramerLadder]
  norm_num

private lemma cramer_chunk_3 :
    IsCramerLadder 198769 602411
      [(209227, 17), (219953, 17), (230941, 17), (242201, 17), (253741, 17), (265547, 17),
       (278347, 18), (291443, 18), (304849, 18), (318559, 18), (332573, 18), (346891, 18),
       (361511, 18), (376417, 18), (391639, 18), (407179, 18), (423019, 18), (439171, 18),
       (455627, 18), (472393, 18), (489457, 18), (506809, 18), (524453, 18), (543427, 19),
       (562753, 19), (582419, 19), (602411, 19)] := by
  simp only [IsCramerLadder]
  norm_num

private lemma cramer_chunk_4 :
    IsCramerLadder 602411 1220839
      [(622751, 19), (643439, 19), (664471, 19), (685819, 19), (707527, 19), (729577, 19),
       (751969, 19), (774703, 19), (797773, 19), (821173, 19), (844927, 19), (869021, 19),
       (893449, 19), (918223, 19), (943343, 19), (968809, 19), (994603, 19), (1020751, 19),
       (1047239, 19), (1074071, 19), (1102669, 20), (1131643, 20), (1161001, 20),
       (1190737, 20), (1220839, 20)] := by
  simp only [IsCramerLadder]
  norm_num

private lemma exists_prime_Ioc_add_two_sqrt_log_small {x : ℝ} (hx2 : 2 ≤ x)
    (hx_hi : x < 1220839) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + 2 * Real.sqrt x * Real.log x := by
  by_cases h1 : x < 24943
  · exact exists_prime_of_isCramerLadder cramer_chunk_1 hx2 h1
  · push Not at h1
    by_cases h2 : x < 198769
    · exact exists_prime_of_isCramerLadder cramer_chunk_2 h1 h2
    · push Not at h2
      by_cases h3 : x < 602411
      · exact exists_prime_of_isCramerLadder cramer_chunk_3 h2 h3
      · push Not at h3
        exact exists_prime_of_isCramerLadder cramer_chunk_4 h3 hx_hi

/-- **Global explicit Cramér prime-interval theorem under RH**: assuming `RiemannHypothesis`, for
every real $x \ge 2$ there exists a prime $p$ with $x < p \le x + 2 \sqrt{x} \log x$. -/
theorem exists_prime_Ioc_add_two_sqrt_log_of_rh (hRH : RiemannHypothesis)
    {x : ℝ} (hx : 2 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + 2 * Real.sqrt x * Real.log x := by
  by_cases hx_large : Real.exp 14 ≤ x
  · exact exists_prime_Ioc_add_two_sqrt_log_of_rh_large hRH hx_large
  · push Not at hx_large
    exact exists_prime_Ioc_add_two_sqrt_log_small hx (hx_large.trans (exp_14_lt.trans (by norm_num)))

/-- **Explicit Cramér RH prime-gap bound ($C = 2$, all $n$)**: assuming `RiemannHypothesis`, every
prime gap satisfies $p_{n+1} - p_n \le 2 \sqrt{p_n} \log p_n$ for all $n \in \mathbb{N}$. -/
theorem primeGap_le_two_sqrt_log_of_rh (hRH : RiemannHypothesis) (n : ℕ) :
    (PaperLib.Nat.primeGap n : ℝ) ≤
      2 * Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime n).two_le
  obtain ⟨p, hp, hgt, hle⟩ := exists_prime_Ioc_add_two_sqrt_log_of_rh hRH hp2
  have hgt_nat : Nat.nth Nat.Prime n < p := by exact_mod_cast hgt
  have hsucc_le : Nat.nth Nat.Prime (n + 1) ≤ p := nth_prime_succ_le_of_lt hp hgt_nat
  have hgap_cast : (PaperLib.Nat.primeGap n : ℝ) =
      (Nat.nth Nat.Prime (n + 1) : ℝ) - (Nat.nth Nat.Prime n : ℝ) := by
    rw [PaperLib.Nat.primeGap_def, Nat.cast_sub (PaperLib.Nat.nth_prime_le_nth_prime_succ n)]
  have hsucc_R : (Nat.nth Nat.Prime (n + 1) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hsucc_le
  linarith

/-- Assuming `RiemannHypothesis`, `PaperLib.Nat.HasRHPrimeGapBound 2` holds unconditionally on the
assumption `RiemannHypothesis`. -/
theorem hasRHPrimeGapBound_two_of_rh (hRH : RiemannHypothesis) :
    PaperLib.Nat.HasRHPrimeGapBound 2 :=
  PaperLib.Nat.hasRHPrimeGapBound_iff.mpr fun n _ ↦ primeGap_le_two_sqrt_log_of_rh hRH n

/-- Assuming `RiemannHypothesis`, Cramér's conditional RH prime-gap bound
`PaperLib.Nat.CramerRHPrimeGapBound` holds. -/
theorem cramerRHPrimeGapBound_of_rh (hRH : RiemannHypothesis) :
    PaperLib.Nat.CramerRHPrimeGapBound :=
  PaperLib.Nat.cramerRHPrimeGapBound_iff.mpr ⟨2, by norm_num, hasRHPrimeGapBound_two_of_rh hRH⟩

/-- Big-$O$ form of Cramér's prime-gap bound under `RiemannHypothesis`:
`primeGap n =O[atTop] fun n ↦ √(p_n) log(p_n)`. -/
theorem isBigO_primeGap_sqrt_mul_log_of_rh (hRH : RiemannHypothesis) :
    (fun n : ℕ ↦ (PaperLib.Nat.primeGap n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ) :=
  PaperLib.Nat.cramerRHPrimeGapBound_iff_isBigO.mp (cramerRHPrimeGapBound_of_rh hRH)

/-- **Asymptotic constant $C = 8/5$ for prime gaps under RH**: for every $n$ with
$p_n \ge e^{20}$, $p_{n+1} - p_n \le \frac{8}{5} \sqrt{p_n} \log p_n$. -/
theorem primeGap_le_eight_fifths_sqrt_log_of_rh (hRH : RiemannHypothesis) {n : ℕ}
    (hn : Real.exp 20 ≤ (Nat.nth Nat.Prime n : ℝ)) :
    (PaperLib.Nat.primeGap n : ℝ) ≤
      (8 / 5 : ℝ) * Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ) := by
  obtain ⟨p, hp, hgt, hle⟩ := exists_prime_Ioc_add_eight_fifths_sqrt_log_of_rh hRH hn
  have hgt_nat : Nat.nth Nat.Prime n < p := by exact_mod_cast hgt
  have hsucc_le : Nat.nth Nat.Prime (n + 1) ≤ p := nth_prime_succ_le_of_lt hp hgt_nat
  have hgap_cast : (PaperLib.Nat.primeGap n : ℝ) =
      (Nat.nth Nat.Prime (n + 1) : ℝ) - (Nat.nth Nat.Prime n : ℝ) := by
    rw [PaperLib.Nat.primeGap_def, Nat.cast_sub (PaperLib.Nat.nth_prime_le_nth_prime_succ n)]
  have hsucc_R : (Nat.nth Nat.Prime (n + 1) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hsucc_le
  linarith

/-! ### 4. Direct Differencing Transfer, Schoenfeld Benchmark, Cubes, and `α`-Powers -/

/-- **Unconditional direct-differencing transfer**: if $|\vartheta(t) - t| \le C \sqrt{t} (\log t)^2$
for all $t \ge X_0$, then for sufficiently large $x$ there is a prime in
$(x, x + 3 C \sqrt{x} (\log x)^2]$. -/
theorem exists_prime_Ioc_of_abs_theta_sub_le {C X₀ : ℝ} (hC : 0 < C) (hX₀ : 2 ≤ X₀)
    (hbd : ∀ t : ℝ, X₀ ≤ t → |Chebyshev.theta t - t| ≤ C * Real.sqrt t * (Real.log t) ^ 2) :
    ∃ X₁ : ℝ, X₀ ≤ X₁ ∧ ∀ x : ℝ, X₁ ≤ x →
      ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + 3 * C * Real.sqrt x * (Real.log x) ^ 2 := by
  set M : ℝ := max 1 (60 * C)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMC : 60 * C ≤ M := le_max_right _ _
  set X₁ : ℝ := max (max X₀ (Real.exp 10)) ((16 * M) ^ 4)
  refine ⟨X₁, (le_max_left _ _).trans (le_max_left _ _), fun x hx ↦ ?_⟩
  have hxX₀ : X₀ ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hxExp : Real.exp 10 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hxM : (16 * M) ^ 4 ≤ x := (le_max_right _ _).trans hx
  have hx2 : 2 ≤ x := hX₀.trans hxX₀
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_10 : 10 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hxExp
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog_bd : Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) :=
    (Real.log_le_rpow_div hx_pos.le (by norm_num : (0 : ℝ) < 1 / 8)).trans_eq (by ring)
  have hlog_sq_x : (Real.log x) ^ 2 / Real.sqrt x ≤ 4 / M := by
    have hsq : (Real.log x) ^ 2 ≤ 64 * x ^ (1 / 4 : ℝ) := by
      calc (Real.log x) ^ 2 ≤ (8 * x ^ (1 / 8 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hlogx_pos.le hlog_bd 2
        _ = 64 * (x ^ (1 / 8 : ℝ)) ^ 2 := by ring
        _ = 64 * x ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 2; norm_num
    have hx14 : 16 * M ≤ x ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hxM (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h2 : ((16 * M) ^ 4) ^ (1 / 4 : ℝ) = 16 * M := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [h2] at h1
    have hsqrt_eq : Real.sqrt x = x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; congr 1; norm_num
    calc (Real.log x) ^ 2 / Real.sqrt x
        ≤ (64 * x ^ (1 / 4 : ℝ)) / (x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) :=
          div_le_div₀ (by positivity) hsq (by positivity) (by rw [hsqrt_eq])
      _ = 64 / x ^ (1 / 4 : ℝ) := by
          have hne : x ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
          field_simp [hne]
      _ ≤ 64 / (16 * M) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hx14
      _ = 4 / M := by ring
  set y : ℝ := x + 3 * C * Real.sqrt x * (Real.log x) ^ 2
  have hy_gt : x < y := by
    have : 0 < 3 * C * Real.sqrt x * (Real.log x) ^ 2 := by positivity
    dsimp only [y]; linarith
  have hy_le : y ≤ (121 / 100 : ℝ) * x := by
    have hprod : 3 * C * Real.sqrt x * (Real.log x) ^ 2 =
        (3 * C * ((Real.log x) ^ 2 / Real.sqrt x)) * x := by
      have hsx2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      calc 3 * C * Real.sqrt x * (Real.log x) ^ 2
          = 3 * C * ((Real.log x) ^ 2 / Real.sqrt x) * (Real.sqrt x * Real.sqrt x) := by
            field_simp [hsx_pos.ne']
        _ = (3 * C * ((Real.log x) ^ 2 / Real.sqrt x)) * x := by rw [hsx2]
    have hcoeff : 3 * C * ((Real.log x) ^ 2 / Real.sqrt x) ≤ 21 / 100 := by
      calc 3 * C * ((Real.log x) ^ 2 / Real.sqrt x)
          ≤ 3 * C * (4 / M) := mul_le_mul_of_nonneg_left hlog_sq_x (by positivity)
        _ = 12 * C / M := by ring
        _ ≤ 12 * C / (60 * C) := div_le_div_of_nonneg_left (by positivity) (by positivity) hMC
        _ = 1 / 5 := by field_simp [hC.ne']; norm_num
        _ ≤ 21 / 100 := by norm_num
    have hx_nn : 0 ≤ x := hx_pos.le
    dsimp only [y]
    nlinarith [hprod, hcoeff]
  have hy_X₀ : X₀ ≤ y := hxX₀.trans hy_gt.le
  have hy_2x : y ≤ 2 * x := hy_le.trans (by linarith)
  have hsy_le : Real.sqrt y ≤ (11 / 10 : ℝ) * Real.sqrt x := by
    calc Real.sqrt y ≤ Real.sqrt ((11 / 10 : ℝ) ^ 2 * x) :=
          Real.sqrt_le_sqrt (by linarith [hy_le])
      _ = Real.sqrt ((11 / 10 : ℝ) ^ 2) * Real.sqrt x := Real.sqrt_mul (by norm_num) x
      _ = (11 / 10 : ℝ) * Real.sqrt x := by rw [Real.sqrt_sq (by norm_num)]
  have hlogy_le : Real.log y ≤ (11 / 10 : ℝ) * Real.log x := by
    have h1 : Real.log y ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hy_2x
    rw [Real.log_mul two_ne_zero hx_pos.ne'] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hbd_x := (abs_le.mp (hbd x hxX₀)).2
  have hbd_y := (abs_le.mp (hbd y hy_X₀)).1
  have herr_y : C * Real.sqrt y * (Real.log y) ^ 2 ≤
      (1331 / 1000 : ℝ) * (C * Real.sqrt x * (Real.log x) ^ 2) := by
    have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    have hsq : (Real.log y) ^ 2 ≤ (121 / 100 : ℝ) * (Real.log x) ^ 2 := by
      calc (Real.log y) ^ 2 ≤ ((11 / 10 : ℝ) * Real.log x) ^ 2 :=
            pow_le_pow_left₀ hlogy_nn hlogy_le 2
        _ = (121 / 100 : ℝ) * (Real.log x) ^ 2 := by ring
    calc C * Real.sqrt y * (Real.log y) ^ 2
        ≤ C * ((11 / 10 : ℝ) * Real.sqrt x) * ((121 / 100 : ℝ) * (Real.log x) ^ 2) := by gcongr
      _ = (1331 / 1000 : ℝ) * (C * Real.sqrt x * (Real.log x) ^ 2) := by ring
  have hdiff_pos : 0 < Chebyshev.theta y - Chebyshev.theta x := by
    have hpos : 0 < C * Real.sqrt x * (Real.log x) ^ 2 := by positivity
    have hyx : y - x = 3 * C * Real.sqrt x * (Real.log x) ^ 2 := by dsimp only [y]; ring
    linarith
  have htheta_lt : Chebyshev.theta x < Chebyshev.theta y := by linarith
  obtain ⟨p, hp, hxp, hpy⟩ := Chebyshev.exists_prime_Ioc_floor_of_theta_lt htheta_lt
  exact ⟨p, hp, hxp, hpy⟩

/-- **Schoenfeld short-interval benchmark under RH**: assuming `RiemannHypothesis`, for every real
$x \ge e^{21}$ there exists a prime $p$ with $x < p \le x + \frac{\sqrt{x} (\log x)^2}{4\pi}$. -/
theorem exists_prime_Ioc_add_schoenfeld_of_rh (hRH : RiemannHypothesis)
    {x : ℝ} (hx : Real.exp 21 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧
      (p : ℝ) ≤ x + Real.sqrt x * (Real.log x) ^ 2 / (4 * π) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 21) hx
  have hx20 : Real.exp 20 ≤ x := (Real.exp_le_exp.mpr (by norm_num)).trans hx
  obtain ⟨p, hp, hxp, hpx⟩ := exists_prime_Ioc_add_eight_fifths_sqrt_log_of_rh hRH hx20
  have hlog21 : 21 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have h85_le : (8 / 5 : ℝ) ≤ Real.log x / (4 * π) := by
    rw [le_div_iff₀ (by positivity)]
    have hpi : π < 3.1416 := Real.pi_lt_d4
    linarith
  have hmul : (8 / 5 : ℝ) * Real.sqrt x * Real.log x ≤
      Real.sqrt x * (Real.log x) ^ 2 / (4 * π) := by
    have h1 := mul_le_mul_of_nonneg_right h85_le
      (mul_nonneg (Real.sqrt_nonneg x) (by linarith : 0 ≤ Real.log x))
    calc (8 / 5 : ℝ) * Real.sqrt x * Real.log x
        = (8 / 5 : ℝ) * (Real.sqrt x * Real.log x) := by ring
      _ ≤ (Real.log x / (4 * π)) * (Real.sqrt x * Real.log x) := h1
      _ = Real.sqrt x * (Real.log x) ^ 2 / (4 * π) := by ring
  exact ⟨p, hp, hxp, hpx.trans (by linarith)⟩

/-! ### 4b. Certified 99-Prime Cube Ladder and Primes Between Consecutive Cubes / `α`-Powers -/

private def IsCubeLadder : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | a, b, [] => b ≤ a
  | a, b, (p, m) :: rest =>
      p.Prime ∧ a < p ∧ m ^ 3 ≤ 64 * a ∧ 64 * p < (m + 4) ^ 3 ∧ IsCubeLadder p b rest

private lemma exists_prime_of_isCubeLadder :
    ∀ {a b : ℕ} {L : List (ℕ × ℕ)}, IsCubeLadder a b L →
      ∀ {x : ℝ}, (a : ℝ) ≤ x ^ 3 → x ^ 3 < (b : ℝ) → 0 ≤ x →
        ∃ p : ℕ, p.Prime ∧ x ^ 3 < (p : ℝ) ∧ (p : ℝ) < (x + 1) ^ 3
  | a, b, [], h, x, hax, hxb, _ => by
      have hba : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
      linarith
  | a, b, (p, m) :: rest, ⟨hp, _, hm_le, hp_lt, hrest⟩, x, hax, hxb, hx0 => by
      by_cases hxp : x ^ 3 < (p : ℝ)
      · have hm_real : ((m : ℝ) / 4) ^ 3 ≤ x ^ 3 := by
          have hm64 : (m : ℝ) ^ 3 ≤ 64 * (a : ℝ) := by exact_mod_cast hm_le
          linarith [show ((m : ℝ) / 4) ^ 3 = (m : ℝ) ^ 3 / 64 by ring]
        have hm_le_x : (m : ℝ) / 4 ≤ x := by
          by_contra! hgt
          have hpow : x ^ 3 < ((m : ℝ) / 4) ^ 3 :=
            pow_lt_pow_left₀ hgt hx0 (by norm_num)
          linarith
        have hp_lt_R : (p : ℝ) < (((m : ℝ) + 4) / 4) ^ 3 := by
          have hnat : 64 * (p : ℝ) < ((m : ℝ) + 4) ^ 3 := by exact_mod_cast hp_lt
          linarith [show (((m : ℝ) + 4) / 4) ^ 3 = ((m : ℝ) + 4) ^ 3 / 64 by ring]
        have hm4_le : ((m : ℝ) + 4) / 4 ≤ x + 1 := by linarith
        have hpow_hi : (((m : ℝ) + 4) / 4) ^ 3 ≤ (x + 1) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hm4_le 3
        exact ⟨p, hp, hxp, hp_lt_R.trans_le hpow_hi⟩
      · exact exists_prime_of_isCubeLadder hrest (le_of_not_gt hxp) hxb hx0

private lemma cube_chunk_1 :
    IsCubeLadder 1 7993
      [(7, 4), (19, 7), (41, 10), (73, 13), (113, 16), (181, 19), (271, 22), (379, 25),
       (509, 28), (661, 31), (857, 34), (1069, 37), (1327, 40), (1621, 43), (1951, 46),
       (2311, 49), (2741, 52), (3209, 55), (3719, 58), (4289, 61), (4909, 64), (5591, 67),
       (6329, 70), (7129, 73), (7993, 76)] := by
  simp only [IsCubeLadder]
  norm_num

private lemma cube_chunk_2 :
    IsCubeLadder 7993 58171
      [(8933, 79), (9931, 82), (11003, 85), (12163, 88), (13381, 91), (14699, 94), (16097, 97),
       (17573, 100), (19141, 103), (20789, 106), (22543, 109), (24379, 112), (26321, 115),
       (28351, 118), (30517, 121), (32749, 124), (35117, 127), (37591, 130), (40177, 133),
       (42863, 136), (45677, 139), (48623, 142), (51683, 145), (54869, 148), (58171, 151)] := by
  simp only [IsCubeLadder]
  norm_num

private lemma cube_chunk_3 :
    IsCubeLadder 58171 190097
      [(61627, 154), (65203, 157), (68917, 160), (72767, 163), (76757, 166), (80897, 169),
       (85159, 172), (89611, 175), (94169, 178), (98929, 181), (103813, 184), (108869, 187),
       (114083, 190), (119447, 193), (124991, 196), (130699, 199), (136573, 202), (142619, 205),
       (148873, 208), (155269, 211), (161873, 214), (168643, 217), (175601, 220), (182747, 223),
       (190097, 226)] := by
  simp only [IsCubeLadder]
  norm_num

private lemma cube_chunk_4 :
    IsCubeLadder 190097 430357
      [(197641, 229), (205357, 232), (213307, 235), (221413, 238), (229781, 241), (238321, 244),
       (247073, 247), (256033, 250), (265207, 253), (274609, 256), (284237, 259), (294067, 262),
       (304127, 265), (314423, 268), (324949, 271), (335693, 274), (346669, 277), (357883, 280),
       (369361, 283), (381077, 286), (393017, 289), (405221, 292), (417649, 295), (430357, 298)] := by
  simp only [IsCubeLadder]
  norm_num

private lemma exists_prime_between_cubes_small {x : ℝ} (hx1 : 1 ≤ x) (hx75 : x < 75) :
    ∃ p : ℕ, p.Prime ∧ x ^ 3 < (p : ℝ) ∧ (p : ℝ) < (x + 1) ^ 3 := by
  have hx0 : 0 ≤ x := by linarith
  have h1nat : 1 ≤ x ^ 3 := one_le_pow₀ hx1
  have h1 : ((1 : ℕ) : ℝ) ≤ x ^ 3 := by simpa only [Nat.cast_one] using h1nat
  have hhi : x ^ 3 < 430357 := by
    have : x ^ 3 < 75 ^ 3 := pow_lt_pow_left₀ hx75 hx0 (by norm_num)
    linarith [show (75 : ℝ) ^ 3 < 430357 by norm_num]
  by_cases hc1 : x ^ 3 < 7993
  · exact exists_prime_of_isCubeLadder cube_chunk_1 h1 hc1 hx0
  · push Not at hc1
    by_cases hc2 : x ^ 3 < 58171
    · exact exists_prime_of_isCubeLadder cube_chunk_2 hc1 hc2 hx0
    · push Not at hc2
      by_cases hc3 : x ^ 3 < 190097
      · exact exists_prime_of_isCubeLadder cube_chunk_3 hc2 hc3 hx0
      · push Not at hc3
        exact exists_prime_of_isCubeLadder cube_chunk_4 hc3 hhi hx0

/-- **Primes between consecutive cubes for all $x \ge 1$ under RH**: assuming `RiemannHypothesis`,
for every real $x \ge 1$ there exists a prime $p$ with $x^3 < p < (x + 1)^3$. -/
theorem exists_prime_between_cubes_of_rh (hRH : RiemannHypothesis) {x : ℝ} (hx : 1 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x ^ 3 < (p : ℝ) ∧ (p : ℝ) < (x + 1) ^ 3 := by
  by_cases hx75 : 75 ≤ x
  · have hx3_ge2 : 2 ≤ x ^ 3 :=
      (by norm_num : (2 : ℝ) ≤ 75 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hx75 3)
    obtain ⟨p, hp, hgt, hle⟩ := exists_prime_Ioc_add_two_sqrt_log_of_rh hRH hx3_ge2
    have h75_exp : (75 : ℝ) ≤ Real.exp (432 / 100 : ℝ) := by
      have hpow : (368 / 125 : ℝ) ^ 4 ≤ Real.exp (432 / 100 : ℝ) :=
        ExplicitPrimeAbundancy.exp_ge_pow_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith [show (75 : ℝ) ≤ (368 / 125 : ℝ) ^ 4 by norm_num]
    have h75_exp2 : Real.exp 2 ≤ 75 := by
      have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have he_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    have hlog_div : Real.log x / Real.sqrt x ≤ (432 / 100) / Real.sqrt 75 := by
      have h75_pos : (0 : ℝ) < 75 := by norm_num
      set u₀ : ℝ := Real.log 75
      have hu₀_ge2 : 2 ≤ u₀ := (Real.le_log_iff_exp_le h75_pos).mpr h75_exp2
      have hu₀_le : u₀ ≤ 432 / 100 := (Real.log_le_iff_le_exp h75_pos).mpr h75_exp
      have h75_eq : Real.exp u₀ = 75 := Real.exp_log h75_pos
      have hx_ge : Real.exp u₀ ≤ x := h75_eq.symm ▸ hx75
      have hmono := log_div_sqrt_le hu₀_ge2 (Real.sqrt_pos.mpr h75_pos) (h75_eq.symm ▸ le_rfl) hx_ge
      exact hmono.trans (div_le_div_of_nonneg_right hu₀_le (Real.sqrt_nonneg 75))
    have h2log_lt_sqrt : 2 * Real.log x < Real.sqrt x := by
      have hnum : 2 * ((432 / 100 : ℝ) / Real.sqrt 75) < 1 := by
        rw [mul_div_assoc', div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
        have hsqrt75 : (865 / 100 : ℝ) < Real.sqrt 75 := by
          rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith
      have h2 : 2 * (Real.log x / Real.sqrt x) < 1 :=
        (mul_le_mul_of_nonneg_left hlog_div (by norm_num)).trans_lt hnum
      have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
      rwa [mul_div_assoc', div_lt_one hsx_pos] at h2
    have hx_pos : 0 < x := by linarith
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hgap_lt : 2 * Real.sqrt (x ^ 3) * Real.log (x ^ 3) < (x + 1) ^ 3 - x ^ 3 := by
      have hsq : Real.sqrt (x ^ 3) = x * Real.sqrt x := by
        rw [show x ^ 3 = x ^ 2 * x by ring, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx_pos.le]
      have hlg : Real.log (x ^ 3) = 3 * Real.log x := by rw [Real.log_pow, Nat.cast_ofNat]
      rw [hsq, hlg]
      have h1 : 2 * (x * Real.sqrt x) * (3 * Real.log x) = 3 * x * (Real.sqrt x * (2 * Real.log x)) := by ring
      have h2 : 3 * x * (Real.sqrt x * (2 * Real.log x)) < 3 * x * (Real.sqrt x * Real.sqrt x) := by
        have hpos : 0 < 3 * x * Real.sqrt x := by positivity
        nlinarith [h2log_lt_sqrt]
      have h3 : 3 * x * (Real.sqrt x * Real.sqrt x) = 3 * x ^ 2 := by
        rw [Real.mul_self_sqrt hx_pos.le]; ring
      linarith [show (x + 1) ^ 3 - x ^ 3 = 3 * x ^ 2 + 3 * x + 1 by ring]
    exact ⟨p, hp, hgt, hle.trans_lt (by linarith)⟩
  · push Not at hx75
    exact exists_prime_between_cubes_small hx hx75

/-- **Primes between consecutive $\alpha$-powers for every $\alpha > 2$ under RH**: assuming
`RiemannHypothesis`, for every real $\alpha > 2$ there exists $X_0 \ge 1$ such that for all
$x \ge X_0$, there exists a prime $p$ with $x^\alpha < p < (x + 1)^\alpha$. -/
theorem exists_prime_between_rpow_of_rh (hRH : RiemannHypothesis) {α : ℝ} (hα : 2 < α) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ∃ p : ℕ, p.Prime ∧ x ^ α < (p : ℝ) ∧ (p : ℝ) < (x + 1) ^ α := by
  set η : ℝ := (α - 2) / 4
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  set X₀ : ℝ := max 2 ((2 / η + 1) ^ (1 / η))
  refine ⟨X₀, le_trans one_le_two (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hx_pow_ge : 2 ≤ x ^ α := by
    have h1 : (2 : ℝ) ^ α ≤ x ^ α := Real.rpow_le_rpow (by norm_num) hx2 (by linarith)
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ α := by
      have h1_le : (1 : ℝ) ≤ α := by linarith
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1_le
    exact h2.trans h1
  obtain ⟨p, hp, hgt, hle⟩ := exists_prime_Ioc_add_two_sqrt_log_of_rh hRH hx_pow_ge
  have hxη : 2 / η + 1 ≤ x ^ η := by
    have hpow := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hx) hη_pos.le
    have hid : ((2 / η + 1) ^ (1 / η)) ^ η = 2 / η + 1 := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη_pos.ne', Real.rpow_one]
    rwa [hid] at hpow
  have hdiff_lo : α * x ^ (α - 1) ≤ (x + 1) ^ α - x ^ α := by
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ α) (Set.Icc x (x + 1)) := fun t ht ↦
      (Real.continuousAt_rpow_const t α (Or.inl (by linarith [ht.1]))).continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo x (x + 1), HasDerivAt (fun s : ℝ ↦ s ^ α) (α * t ^ (α - 1)) t :=
      fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ t ^ α) (fun t ↦ α * t ^ (α - 1))
      (by linarith : x < x + 1) hcont hderiv
    rw [show x + 1 - x = (1 : ℝ) by ring, div_one] at hslope
    have hc_gt : x ^ (α - 1) ≤ c ^ (α - 1) :=
      Real.rpow_le_rpow hx_pos.le hc.1.le (by linarith)
    calc α * x ^ (α - 1) ≤ α * c ^ (α - 1) := mul_le_mul_of_nonneg_left hc_gt (by linarith)
      _ = (x + 1) ^ α - x ^ α := hslope
  have hlog_bd : Real.log x ≤ x ^ η / η := Real.log_le_rpow_div hx_pos.le hη_pos
  have hsplit : x ^ (α - 1) = x ^ (α / 2 + η) * x ^ η := by
    rw [← Real.rpow_add hx_pos]
    congr 1; dsimp only [η]; ring
  have hgap_lt : 2 * Real.sqrt (x ^ α) * Real.log (x ^ α) < α * x ^ (α - 1) := by
    have hsq : Real.sqrt (x ^ α) = x ^ (α / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; congr 1; ring
    have hlg : Real.log (x ^ α) = α * Real.log x := Real.log_rpow hx_pos α
    rw [hsq, hlg]
    have h1 : 2 * x ^ (α / 2) * (α * Real.log x) ≤ α * ((2 / η) * x ^ (α / 2 + η)) := by
      have h2 : 2 * Real.log x ≤ (2 / η) * x ^ η := by
        calc 2 * Real.log x ≤ 2 * (x ^ η / η) := mul_le_mul_of_nonneg_left hlog_bd (by norm_num)
          _ = (2 / η) * x ^ η := by ring
      calc 2 * x ^ (α / 2) * (α * Real.log x)
          = α * (x ^ (α / 2) * (2 * Real.log x)) := by ring
        _ ≤ α * (x ^ (α / 2) * ((2 / η) * x ^ η)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx_pos.le _)) (by linarith)
        _ = α * ((2 / η) * (x ^ (α / 2) * x ^ η)) := by ring
        _ = α * ((2 / η) * x ^ (α / 2 + η)) := by rw [← Real.rpow_add hx_pos]
    have h2 : (2 / η) * x ^ (α / 2 + η) < x ^ (α - 1) := by
      rw [hsplit]
      have hpos : 0 < x ^ (α / 2 + η) := Real.rpow_pos_of_pos hx_pos _
      calc (2 / η) * x ^ (α / 2 + η) = x ^ (α / 2 + η) * (2 / η) := by ring
        _ < x ^ (α / 2 + η) * x ^ η := mul_lt_mul_of_pos_left (by linarith) hpos
    exact h1.trans_lt (mul_lt_mul_of_pos_left h2 (by linarith))
  exact ⟨p, hp, hgt, hle.trans_lt (by linarith)⟩

/-! ### 5. Uniform Short-Interval Prime Number Theorem under RH (`θ > 1/2`) -/

private lemma zetaZeroCount_coarse_le {T : ℝ} (hT : 10 ≤ T) :
    (ExplicitPrimeAbundancy.zetaZeroCount T : ℝ) ≤ T * Real.log T + 22 := by
  have h1 := (abs_le.mp (ExplicitPrimeAbundancy.abs_zetaZeroCount_sub_main_le hT)).2
  have hT_pos : 0 < T := by linarith
  have hT_2pi : 1 ≤ T / (2 * π) := by
    rw [one_le_div (by positivity)]; linarith [Real.pi_lt_d4]
  have hlog_le : Real.log (T / (2 * π)) ≤ Real.log T :=
    Real.log_le_log (by positivity) (div_le_self hT_pos.le (by linarith [Real.pi_gt_three]))
  have hmain_le : (T / (2 * π)) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8 ≤
      (T / (2 * π)) * Real.log T + 7 / 8 := by
    have hneg : 0 ≤ T / (2 * π) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hlog_le hneg]
  have hpi6 : (T / (2 * π)) + 4 ≤ T := by
    have h1' : T / (2 * π) ≤ T / 6 :=
      div_le_div_of_nonneg_left hT_pos.le (by norm_num) (by linarith [Real.pi_gt_three])
    linarith
  have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hcomb : (T / (2 * π) + 4) * Real.log T ≤ T * Real.log T :=
    mul_le_mul_of_nonneg_right hpi6 hlog_nn
  linarith

private lemma hann_diff_coarse_of_rh (hRH : RiemannHypothesis)
    {L x₁ x₂ Y₁ Y₂ : ℝ} (hL : 0 < L) (hL_ub : L ≤ 1 / 100)
    (hx₁ : 2 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂_ub : x₂ ≤ 2 * x₁)
    (hY₁ : 10 ≤ Y₁) (hY₁₂ : Y₁ ≤ Y₂) (hY₂_eq : Y₂ = 3 * π / L)
    (hY₂_x1 : Y₂ ≤ x₁ ^ 2) :
    |(hannPsi L x₂ - hannPsi L x₁) - (x₂ - x₁) * (ExplicitPrimeAbundancy.hannLaplace L 1).re| ≤
      300 * Real.sqrt x₁ * Real.log x₁ +
        2 * ((x₂ - x₁) / Real.sqrt x₁) * (Y₁ * Real.log Y₁ + 22) +
        6 * Real.sqrt x₁ * (Real.log (Y₂ / Y₁) * Real.log Y₂ + 2 * Real.log Y₂ + 10) := by
  have hx₁_ge1 : 1 ≤ x₁ := by linarith
  have hx₂_ge1 : 1 ≤ x₂ := hx₁_ge1.trans hx₁₂
  have hx₁_pos : 0 < x₁ := by linarith
  have hY₁_pos : 0 < Y₁ := by linarith
  have hY₂_pos : 0 < Y₂ := by linarith
  have hY₂_ge10 : 10 ≤ Y₂ := hY₁.trans hY₁₂
  have hω : 2 * π / L < Y₂ := by
    rw [hY₂_eq]; exact div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hL
  set M_B : ℝ :=
    ((x₂ - x₁) / Real.sqrt x₁) * (Y₁ * Real.log Y₁ + 22) +
    3 * Real.sqrt x₁ * (Real.log (Y₂ / Y₁) * Real.log Y₂ + 2 * Real.log Y₂ + 10)
  have hB : ∀ T : ℝ, 1 ≤ T → zetaZeroDiffSum L x₁ x₂ T ≤ M_B := by
    intro T _
    have h3b := zetaZeroDiffSum_le_three_bands_of_rh hRH hL hx₁_ge1 hx₁₂ hY₁ hY₁₂ hω (T := T)
    dsimp only at h3b
    have hN : (ExplicitPrimeAbundancy.zetaZeroCount Y₁ : ℝ) ≤ Y₁ * Real.log Y₁ + 22 :=
      zetaZeroCount_coarse_le hY₁
    have hband1 : ((x₂ - x₁) / Real.sqrt x₁) * (ExplicitPrimeAbundancy.zetaZeroCount Y₁ : ℝ) ≤
        ((x₂ - x₁) / Real.sqrt x₁) * (Y₁ * Real.log Y₁ + 22) :=
      mul_le_mul_of_nonneg_left hN (div_nonneg (sub_nonneg.mpr hx₁₂) (Real.sqrt_nonneg _))
    have hs₁₂ : Real.sqrt x₁ + Real.sqrt x₂ ≤ 3 * Real.sqrt x₁ := by
      have hsq : Real.sqrt x₂ ≤ 2 * Real.sqrt x₁ := by
        calc Real.sqrt x₂ ≤ Real.sqrt (4 * x₁) := Real.sqrt_le_sqrt (by linarith)
          _ = Real.sqrt ((2 : ℝ) ^ 2 * x₁) := by ring_nf
          _ = Real.sqrt ((2 : ℝ) ^ 2) * Real.sqrt x₁ := Real.sqrt_mul (sq_nonneg 2) x₁
          _ = 2 * Real.sqrt x₁ := by rw [Real.sqrt_sq (by norm_num)]
      linarith
    have hS1_le : zetaZeroPowSumDiff 1 Y₁ Y₂ ≤
        Real.log (Y₂ / Y₁) * Real.log Y₂ + Real.log Y₂ + 5 := by
      have hpow1 := zetaZeroPowSumDiff_one_le hY₁ hY₁₂
      have hY1_2pi : 1 ≤ Y₁ / (2 * π) := by
        rw [one_le_div (by positivity)]; linarith [Real.pi_lt_d4, hY₁]
      have hY2_2pi : 1 ≤ Y₂ / (2 * π) := hY1_2pi.trans (div_le_div_of_nonneg_right hY₁₂ (by positivity))
      have hdiff_log : Real.log (Y₂ / (2 * π)) - Real.log (Y₁ / (2 * π)) = Real.log (Y₂ / Y₁) := by
        rw [← Real.log_div (div_pos hY₂_pos (by positivity)).ne'
          (div_pos hY₁_pos (by positivity)).ne']
        congr 1; field_simp [Real.pi_pos.ne']
      have hlogY1_le : Real.log (Y₁ / (2 * π)) ≤ Real.log Y₂ :=
        Real.log_le_log (div_pos hY₁_pos (by positivity))
          ((div_le_self hY₁_pos.le (by linarith [Real.pi_gt_three])).trans hY₁₂)
      have hlogY2_le : Real.log (Y₂ / (2 * π)) ≤ Real.log Y₂ :=
        Real.log_le_log (div_pos hY₂_pos (by positivity))
          (div_le_self hY₂_pos.le (by linarith [Real.pi_gt_three]))
      have hdiff_nn : 0 ≤ Real.log (Y₂ / Y₁) := Real.log_nonneg ((one_le_div hY₁_pos).mpr hY₁₂)
      have hmain1 : ((Real.log (Y₂ / (2 * π))) ^ 2 - (Real.log (Y₁ / (2 * π))) ^ 2) / (4 * π) ≤
          Real.log (Y₂ / Y₁) * Real.log Y₂ := by
        have hfac : (Real.log (Y₂ / (2 * π))) ^ 2 - (Real.log (Y₁ / (2 * π))) ^ 2 =
            Real.log (Y₂ / Y₁) * (Real.log (Y₂ / (2 * π)) + Real.log (Y₁ / (2 * π))) := by
          rw [← hdiff_log]; ring
        rw [hfac]
        have h1 : Real.log (Y₂ / Y₁) * (Real.log (Y₂ / (2 * π)) + Real.log (Y₁ / (2 * π))) ≤
            Real.log (Y₂ / Y₁) * (2 * Real.log Y₂) :=
          mul_le_mul_of_nonneg_left (by linarith) hdiff_nn
        have hpi4 : 2 / (4 * π) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
        calc Real.log (Y₂ / Y₁) * (Real.log (Y₂ / (2 * π)) + Real.log (Y₁ / (2 * π))) / (4 * π)
            ≤ Real.log (Y₂ / Y₁) * (2 * Real.log Y₂) / (4 * π) :=
              div_le_div_of_nonneg_right h1 (by positivity)
          _ = (2 / (4 * π)) * (Real.log (Y₂ / Y₁) * Real.log Y₂) := by ring
          _ ≤ 1 * (Real.log (Y₂ / Y₁) * Real.log Y₂) :=
              mul_le_mul_of_nonneg_right hpi4 (mul_nonneg hdiff_nn (Real.log_nonneg (by linarith)))
          _ = Real.log (Y₂ / Y₁) * Real.log Y₂ := one_mul _
      have htail1 : 2 * (4 * Real.log Y₁ + 21) / Y₁ + 4 * (1 / Y₁ - 1 / Y₂) ≤ Real.log Y₂ + 5 := by
        have hlog12 : Real.log Y₁ ≤ Real.log Y₂ := Real.log_le_log hY₁_pos hY₁₂
        have h1 : 2 * (4 * Real.log Y₁ + 21) / Y₁ + 4 * (1 / Y₁ - 1 / Y₂) ≤
            (8 * Real.log Y₂ + 46) / 10 := by
          have h46 : 2 * (4 * Real.log Y₁ + 21) / Y₁ + 4 * (1 / Y₁ - 1 / Y₂) ≤
              (8 * Real.log Y₂ + 46) / Y₁ := by
            have : 0 ≤ 4 / Y₂ := by positivity
            linarith [div_le_div_of_nonneg_right
                (by linarith : 2 * (4 * Real.log Y₁ + 21) ≤ 8 * Real.log Y₂ + 42) hY₁_pos.le,
              show 4 * (1 / Y₁ - 1 / Y₂) = 4 / Y₁ - 4 / Y₂ by ring,
              show (8 * Real.log Y₂ + 42) / Y₁ + 4 / Y₁ = (8 * Real.log Y₂ + 46) / Y₁ by ring]
          exact h46.trans (div_le_div_of_nonneg_left
            (by linarith [Real.log_nonneg (by linarith : 1 ≤ Y₂)]) (by norm_num) hY₁)
        have hlogY2_nn : 0 ≤ Real.log Y₂ := Real.log_nonneg (by linarith)
        linarith
      linarith
    have hfac_eq : (8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * Y₂)) ^ 2) =
        (8 / (15 * π)) * Y₂ ^ 3 := by
      have hLY2 : L * Y₂ = 3 * π := by rw [hY₂_eq]; field_simp [hL.ne']
      have hL_eq : L = 3 * π / Y₂ := by rw [← hLY2]; field_simp [hY₂_pos.ne']
      rw [hL_eq]
      field_simp [Real.pi_pos.ne', hY₂_pos.ne']
      ring
    have hS4_le :
        ((8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * Y₂)) ^ 2)) * zetaZeroPowSumDiff 4 Y₂ (max Y₂ T) ≤
          Real.log Y₂ + 5 := by
      have hpow4 := zetaZeroPowSumDiff_four_tail_le hY₂_ge10 (le_max_left Y₂ T)
      have hfac_nn : 0 ≤ (8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * Y₂)) ^ 2) := by
        rw [hfac_eq]; positivity
      have hmul := mul_le_mul_of_nonneg_left hpow4 hfac_nn
      rw [hfac_eq] at hmul
      have hrew : (8 / (15 * π) * Y₂ ^ 3) *
          ((3 * Real.log (Y₂ / (2 * π)) + 1) / (18 * π * Y₂ ^ 3) + (8 * Real.log Y₂ + 43) / Y₂ ^ 4) =
          (4 / (135 * π ^ 2)) * (3 * Real.log (Y₂ / (2 * π)) + 1) +
            (8 / (15 * π)) * ((8 * Real.log Y₂ + 43) / Y₂) := by
        field_simp [Real.pi_pos.ne', hY₂_pos.ne']; ring
      rw [hrew] at hmul
      have hlogY2_nn : 0 ≤ Real.log Y₂ := Real.log_nonneg (by linarith)
      have hmain3 : (4 / (135 * π ^ 2)) * (3 * Real.log (Y₂ / (2 * π)) + 1) ≤
          (1 / 20 : ℝ) * (3 * Real.log Y₂ + 1) := by
        have hY2_2pi : 1 ≤ Y₂ / (2 * π) := by
          rw [one_le_div (by positivity)]; linarith [Real.pi_lt_d4]
        have hlg : Real.log (Y₂ / (2 * π)) ≤ Real.log Y₂ :=
          Real.log_le_log (div_pos hY₂_pos (by positivity))
            (div_le_self hY₂_pos.le (by linarith [Real.pi_gt_three]))
        have hlg_nn : 0 ≤ Real.log (Y₂ / (2 * π)) := Real.log_nonneg hY2_2pi
        have hpi2 : 4 / (135 * π ^ 2) ≤ 1 / 20 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [Real.pi_gt_three]
        exact mul_le_mul hpi2 (by linarith) (by linarith) (by norm_num)
      have htail3 : (8 / (15 * π)) * ((8 * Real.log Y₂ + 43) / Y₂) ≤
          (1 / 5 : ℝ) * ((8 * Real.log Y₂ + 43) / 10) := by
        have hpi8 : 8 / (15 * π) ≤ 1 / 5 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.pi_gt_three]
        have hy : (8 * Real.log Y₂ + 43) / Y₂ ≤ (8 * Real.log Y₂ + 43) / 10 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) hY₂_ge10
        exact mul_le_mul hpi8 hy (by positivity) (by norm_num)
      have hcomb : (1 / 20 : ℝ) * (3 * Real.log Y₂ + 1) + (1 / 5 : ℝ) * ((8 * Real.log Y₂ + 43) / 10) ≤
          Real.log Y₂ + 5 := by linarith only [hlogY2_nn]
      rw [hfac_eq]
      linarith only [hmul, hmain3, htail3, hcomb]
    have hS1_nn : 0 ≤ zetaZeroPowSumDiff 1 Y₁ Y₂ := by
      unfold zetaZeroPowSumDiff
      refine Finset.sum_nonneg fun ρ _ ↦ ?_
      split_ifs with h
      · exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (hY₁_pos.trans h.1).le 1)
      · exact le_rfl
    have hS4_nn : 0 ≤ zetaZeroPowSumDiff 4 Y₂ (max Y₂ T) := by
      unfold zetaZeroPowSumDiff
      refine Finset.sum_nonneg fun ρ _ ↦ ?_
      split_ifs with h
      · exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [h.1]) 4)
      · exact le_rfl
    have hcomb14 :
        (Real.sqrt x₁ + Real.sqrt x₂) * zetaZeroPowSumDiff 1 Y₁ Y₂ +
          (Real.sqrt x₁ + Real.sqrt x₂) *
            ((8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * Y₂)) ^ 2)) *
            zetaZeroPowSumDiff 4 Y₂ (max Y₂ T) ≤
          3 * Real.sqrt x₁ * (Real.log (Y₂ / Y₁) * Real.log Y₂ + 2 * Real.log Y₂ + 10) := by
      have hfac_nn : 0 ≤ (8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * Y₂)) ^ 2) := by
        rw [hfac_eq]; positivity
      have h1 : (Real.sqrt x₁ + Real.sqrt x₂) * zetaZeroPowSumDiff 1 Y₁ Y₂ ≤
          (3 * Real.sqrt x₁) * (Real.log (Y₂ / Y₁) * Real.log Y₂ + Real.log Y₂ + 5) :=
        mul_le_mul hs₁₂ hS1_le hS1_nn (by positivity)
      have h2 : (Real.sqrt x₁ + Real.sqrt x₂) *
            (((8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * Y₂)) ^ 2)) *
              zetaZeroPowSumDiff 4 Y₂ (max Y₂ T)) ≤
          (3 * Real.sqrt x₁) * (Real.log Y₂ + 5) :=
        mul_le_mul hs₁₂ hS4_le (mul_nonneg hfac_nn hS4_nn) (by positivity)
      linarith
    linarith
  have hleft : hannLeftLineBoundSharp L x₁ + hannLeftLineBoundSharp L x₂ ≤
      300 * Real.sqrt x₁ * Real.log x₁ := by
    have h4piL_hi : 4 * π / L + 2 ≤ x₁ ^ 4 := by
      have h4L : 4 * π / L = (4 / 3) * Y₂ := by
        rw [hY₂_eq]; field_simp [Real.pi_pos.ne', hL.ne']
      have h1 : 4 * π / L + 2 ≤ (4 / 3) * x₁ ^ 2 + 2 := by rw [h4L]; linarith
      have hx_sq : 4 ≤ x₁ ^ 2 := by nlinarith
      nlinarith [show x₁ ^ 4 = x₁ ^ 2 * x₁ ^ 2 by ring]
    have h4pi_lo : 1 ≤ 4 * π / L := by
      rw [one_le_div hL]; linarith [Real.pi_gt_three]
    have hlog1 : Real.log (4 * π / L + 2) ≤ 4 * Real.log x₁ := by
      have h1 := Real.log_le_log (by positivity) h4piL_hi
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hlog2 : Real.log (4 * π / L) ≤ 4 * Real.log x₁ :=
      (Real.log_le_log (by positivity) (by linarith)).trans hlog1
    have hlog2_nn : 0 ≤ Real.log (4 * π / L) := Real.log_nonneg h4pi_lo
    have hlogx_pos : 0 < Real.log x₁ := Real.log_pos (by linarith)
    have hlogx_gt : 1 ≤ 2 * Real.log x₁ := by
      linarith [Real.log_two_gt_d9, Real.log_le_log two_pos hx₁]
    have hlogx_le_x : Real.log x₁ ≤ x₁ := (Real.log_le_sub_one_of_pos hx₁_pos).trans (by linarith)
    have hpoly : 40 + (Real.log (4 * π / L + 2) + 28) * (Real.log (4 * π / L) + 1) ≤
        150 * x₁ * Real.log x₁ := by
      have h1 : 40 + (Real.log (4 * π / L + 2) + 28) * (Real.log (4 * π / L) + 1) ≤
          40 + (4 * Real.log x₁ + 28) * (4 * Real.log x₁ + 1) := by gcongr
      have h2 : 40 + (4 * Real.log x₁ + 28) * (4 * Real.log x₁ + 1) =
          16 * (Real.log x₁) ^ 2 + 116 * Real.log x₁ + 68 := by ring
      have h3 : 16 * (Real.log x₁) ^ 2 ≤ 16 * x₁ * Real.log x₁ := by
        calc 16 * (Real.log x₁) ^ 2 = 16 * Real.log x₁ * Real.log x₁ := by ring
          _ ≤ 16 * x₁ * Real.log x₁ := by gcongr
      have h4 : 116 * Real.log x₁ ≤ 58 * x₁ * Real.log x₁ := by nlinarith
      have h5 : (68 : ℝ) ≤ 76 * x₁ * Real.log x₁ := by nlinarith
      linarith
    have hbd_pt : ∀ y : ℝ, x₁ ≤ y →
        hannLeftLineBoundSharp L y ≤ 150 * Real.sqrt x₁ * Real.log x₁ := by
      intro y hy
      rw [hannLeftLineBoundSharp_eq]
      have hy_rpow : y ^ (-(1 / 2 : ℝ)) ≤ (Real.sqrt x₁)⁻¹ := by
        have hy0 : 0 < y := lt_of_lt_of_le hx₁_pos hy
        rw [Real.rpow_neg hy0.le]
        calc (y ^ (1 / 2 : ℝ))⁻¹ ≤ (x₁ ^ (1 / 2 : ℝ))⁻¹ :=
              inv_anti₀ (Real.rpow_pos_of_pos hx₁_pos _) (Real.rpow_le_rpow hx₁_pos.le hy (by norm_num))
          _ = (Real.sqrt x₁)⁻¹ := by rw [Real.sqrt_eq_rpow x₁]
      have hsx1_pos : 0 < Real.sqrt x₁ := Real.sqrt_pos.mpr hx₁_pos
      have hline_nn : 0 ≤ 40 + (Real.log (4 * π / L + 2) + 28) * (Real.log (4 * π / L) + 1) := by
        have h42_nn : 0 ≤ Real.log (4 * π / L + 2) :=
          hlog2_nn.trans (Real.log_le_log (by positivity) (by linarith))
        nlinarith only [h42_nn, hlog2_nn]
      calc y ^ (-(1 / 2 : ℝ)) *
              (40 + (Real.log (4 * π / L + 2) + 28) * (Real.log (4 * π / L) + 1))
          ≤ (Real.sqrt x₁)⁻¹ * (150 * x₁ * Real.log x₁) :=
            mul_le_mul hy_rpow hpoly hline_nn (by positivity)
        _ = 150 * (Real.sqrt x₁ * Real.sqrt x₁ / Real.sqrt x₁) * Real.log x₁ := by
            rw [Real.mul_self_sqrt hx₁_pos.le]; ring
        _ = 150 * Real.sqrt x₁ * Real.log x₁ := by field_simp [hsx1_pos.ne']
    linarith [hbd_pt x₁ le_rfl, hbd_pt x₂ hx₁₂]
  have hexp := hann_diff_explicit_formula_abs_le hL (by linarith) hx₁_ge1 hx₂_ge1 hB
  dsimp only [M_B] at hexp
  linarith

private lemma shortInterval_hann_pair_bound (hRH : RiemannHypothesis)
    {δ A C_hann x y L Y₁ Y₂ a b : ℝ}
    (hδ_pos : 0 < δ) (hδ_le_half : δ ≤ 1 / 2)
    (hC_hann_def : C_hann = 1400 + 24 * max 0 (Real.log (24 * π / δ)))
    (hA_bd : 2 * C_hann / δ ≤ A)
    (hx2 : 2 ≤ x) (hlogx_ge2 : 2 ≤ Real.log x) (hx_24 : 24 * π / δ ≤ x)
    (hy_pos : 0 < y) (hy_lo : A * Real.sqrt x * Real.log x ≤ y) (hy_small : y ≤ x / 100)
    (hy1_ge1 : 1 ≤ y) (hL_pos : 0 < L) (hL_100 : L ≤ 1 / 100)
    (hY₁_eq : Y₁ = x / y) (hY₁_ge10 : 10 ≤ Y₁)
    (hY₂_eq : Y₂ = 3 * π / L) (hY₂_y24 : Y₂ = (24 * π / δ) * Y₁) (hY₁₂ : Y₁ ≤ Y₂)
    (hxa : x ≤ a) (hab : a ≤ b) (hb_ub : b ≤ x + 2 * y) (hba_ub : b - a ≤ 2 * y) :
    |(hannPsi L b - hannPsi L a) - (b - a) * (ExplicitPrimeAbundancy.hannLaplace L 1).re| ≤
      (δ / 2) * y := by
  have hx_pos : 0 < x := by linarith only [hx2]
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_ge2]
  have hY₁_x : Y₁ ≤ x := by
    rw [hY₁_eq]; exact div_le_self hx_pos.le hy1_ge1
  have hY₂_x : Y₂ ≤ x ^ 2 := by
    rw [hY₂_y24, sq]; exact mul_le_mul hx_24 hY₁_x (by positivity) hx_pos.le
  have ha2 : 2 ≤ a := hx2.trans hxa
  have hb_2a : b ≤ 2 * a := by linarith only [hx2, hxa, hb_ub, hy_small]
  have hY₂_a : Y₂ ≤ a ^ 2 := hY₂_x.trans (pow_le_pow_left₀ hx_pos.le hxa 2)
  have hcoarse := hann_diff_coarse_of_rh hRH hL_pos hL_100 ha2 hab hb_2a
    hY₁_ge10 hY₁₂ hY₂_eq hY₂_a
  have ha2x : a ≤ 2 * x := by linarith only [hab, hb_ub, hy_small, hx2]
  have hsa : Real.sqrt a ≤ 2 * Real.sqrt x := by
    calc Real.sqrt a ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith only [ha2x, hx_pos])
      _ = Real.sqrt ((2 : ℝ) ^ 2 * x) := by ring_nf
      _ = Real.sqrt ((2 : ℝ) ^ 2) * Real.sqrt x := Real.sqrt_mul (sq_nonneg 2) x
      _ = 2 * Real.sqrt x := by rw [Real.sqrt_sq (by norm_num)]
  have hloga : Real.log a ≤ 2 * Real.log x := by
    calc Real.log a ≤ Real.log (2 * x) := Real.log_le_log (by linarith only [ha2]) ha2x
      _ = Real.log 2 + Real.log x := Real.log_mul two_ne_zero hx_pos.ne'
      _ ≤ 2 * Real.log x := by linarith only [Real.log_two_lt_d9, hlogx_ge2]
  have hlogY₁ : Real.log Y₁ ≤ Real.log x :=
    Real.log_le_log (by linarith only [hY₁_ge10]) hY₁_x
  have hlogY₂ : Real.log Y₂ ≤ 2 * Real.log x := by
    have h1 := Real.log_le_log (by linarith only [hY₁_ge10, hY₁₂] : 0 < Y₂) hY₂_x
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hratio_eq : Real.log (Y₂ / Y₁) = Real.log (24 * π / δ) := by
    congr 1; rw [hY₂_y24]; field_simp [show Y₁ ≠ 0 by linarith only [hY₁_ge10]]
  have h22_le : Y₁ * Real.log Y₁ + 22 ≤ 3 * Y₁ * Real.log x := by
    have h1 : 22 ≤ 2 * Y₁ * Real.log x := by
      have hYx : 10 * 2 ≤ Y₁ * Real.log x :=
        mul_le_mul hY₁_ge10 hlogx_ge2 (by norm_num) (by positivity)
      linarith only [hYx]
    have h2 : Y₁ * Real.log Y₁ ≤ Y₁ * Real.log x :=
      mul_le_mul_of_nonneg_left hlogY₁ (by positivity)
    linarith only [h1, h2]
  have ht1 : 300 * Real.sqrt a * Real.log a ≤ 1200 * Real.sqrt x * Real.log x := by
    have hprod : Real.sqrt a * Real.log a ≤ (2 * Real.sqrt x) * (2 * Real.log x) :=
      mul_le_mul hsa hloga (Real.log_nonneg (by linarith only [ha2])) (by positivity)
    linarith only [hprod]
  have ht2 : 2 * ((b - a) / Real.sqrt a) * (Y₁ * Real.log Y₁ + 22) ≤ 12 * Real.sqrt x * Real.log x := by
    have hY₁_nn : 0 ≤ Y₁ := by linarith only [hY₁_ge10]
    have hlogY₁_nn : 0 ≤ Real.log Y₁ := Real.log_nonneg (by linarith only [hY₁_ge10])
    have hsa_ge : Real.sqrt x ≤ Real.sqrt a := Real.sqrt_le_sqrt hxa
    have hba_div : (b - a) / Real.sqrt a ≤ 2 * y / Real.sqrt x :=
      div_le_div₀ (by positivity) hba_ub hsx_pos hsa_ge
    have h1 : 2 * ((b - a) / Real.sqrt a) * (Y₁ * Real.log Y₁ + 22) ≤
        2 * (2 * y / Real.sqrt x) * (3 * Y₁ * Real.log x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hba_div (by norm_num)) h22_le (by positivity) (by positivity)
    have heq : 2 * (2 * y / Real.sqrt x) * (3 * Y₁ * Real.log x) = 12 * Real.sqrt x * Real.log x := by
      rw [hY₁_eq]
      field_simp [hsx_pos.ne', hy_pos.ne']
      rw [Real.sq_sqrt hx_pos.le]
      ring
    exact h1.trans_eq heq
  have ht3 : 6 * Real.sqrt a * (Real.log (Y₂ / Y₁) * Real.log Y₂ + 2 * Real.log Y₂ + 10) ≤
      (108 + 24 * max 0 (Real.log (24 * π / δ))) * Real.sqrt x * Real.log x := by
    have hlogY₂_nn : 0 ≤ Real.log Y₂ := Real.log_nonneg (by linarith only [hY₁_ge10, hY₁₂])
    rw [hratio_eq]
    have hbr : Real.log (24 * π / δ) * Real.log Y₂ + 2 * Real.log Y₂ + 10 ≤
        (9 + 2 * max 0 (Real.log (24 * π / δ))) * Real.log x := by
      have h1 : Real.log (24 * π / δ) * Real.log Y₂ ≤
          max 0 (Real.log (24 * π / δ)) * (2 * Real.log x) :=
        mul_le_mul (le_max_right _ _) hlogY₂ hlogY₂_nn (le_max_left _ _)
      have h2 : (10 : ℝ) ≤ 5 * Real.log x := by linarith only [hlogx_ge2]
      linarith only [h1, h2, hlogY₂]
    have h24_ge : 1 ≤ 24 * π / δ := by
      rw [one_le_div hδ_pos]; linarith only [Real.pi_gt_three, hδ_le_half]
    have _unused_nn : 0 ≤ Real.log (24 * π / δ) := Real.log_nonneg h24_ge
    have hprod : 6 * Real.sqrt a * (Real.log (24 * π / δ) * Real.log Y₂ + 2 * Real.log Y₂ + 10) ≤
        6 * (2 * Real.sqrt x) * ((9 + 2 * max 0 (Real.log (24 * π / δ))) * Real.log x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsa (by norm_num)) hbr (by positivity) (by positivity)
    have hid : 6 * (2 * Real.sqrt x) * ((9 + 2 * max 0 (Real.log (24 * π / δ))) * Real.log x) =
        (108 + 24 * max 0 (Real.log (24 * π / δ))) * Real.sqrt x * Real.log x := by ring
    linarith only [hprod, hid]
  have hC_sum : C_hann * Real.sqrt x * Real.log x ≤ (δ / 2) * y := by
    have h1 : C_hann ≤ (δ / 2) * A := by
      have h := mul_le_mul_of_nonneg_left hA_bd hδ_pos.le
      have h2 : δ * (2 * C_hann / δ) = 2 * C_hann := by field_simp [hδ_pos.ne']
      linarith only [h, h2]
    calc C_hann * Real.sqrt x * Real.log x
        = C_hann * (Real.sqrt x * Real.log x) := by ring
      _ ≤ ((δ / 2) * A) * (Real.sqrt x * Real.log x) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (δ / 2) * (A * Real.sqrt x * Real.log x) := by ring
      _ ≤ (δ / 2) * y := mul_le_mul_of_nonneg_left hy_lo (by positivity)
  have htot : 300 * Real.sqrt a * Real.log a +
        2 * ((b - a) / Real.sqrt a) * (Y₁ * Real.log Y₁ + 22) +
        6 * Real.sqrt a * (Real.log (Y₂ / Y₁) * Real.log Y₂ + 2 * Real.log Y₂ + 10) ≤
      C_hann * Real.sqrt x * Real.log x := by
    have h1400 : (1320 + 24 * max 0 (Real.log (24 * π / δ))) * Real.sqrt x * Real.log x ≤
        C_hann * Real.sqrt x * Real.log x := by
      have hle : (1320 + 24 * max 0 (Real.log (24 * π / δ))) ≤ C_hann := by
        linarith only [hC_hann_def]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity)
    linarith only [ht1, ht2, ht3, h1400]
  exact hcoarse.trans (htot.trans hC_sum)

/-- **Uniform short-interval Chebyshev $\psi$ asymptotic under RH**: for every $\varepsilon > 0$,
there exist $A > 0$ and $X_0 \ge 2$ such that for all $x \ge X_0$ and
$A \sqrt{x} \log x \le y \le x$, $|\psi(x + y) - \psi(x) - y| \le \varepsilon y$. -/
theorem exists_shortInterval_psi_asymptotic_of_rh (hRH : RiemannHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x y : ℝ, X₀ ≤ x →
      A * Real.sqrt x * Real.log x ≤ y → y ≤ x →
      |Chebyshev.psi (x + y) - Chebyshev.psi x - y| ≤ ε * y := by
  set δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_leε : δ ≤ ε := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨C_vk, hCvk_pos, hvk⟩ := hRH.exists_abs_psi_sub_self_le_sqrt_mul_log_sq
  have h24pi_pos : 0 < 24 * π / δ := by positivity
  set C_hann : ℝ := 1400 + 24 * max 0 (Real.log (24 * π / δ))
  have hChann_pos : 0 < C_hann := by positivity
  set A : ℝ := max 1 (2 * C_hann / δ)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := by linarith only [hA1]
  have hA_bd : 2 * C_hann / δ ≤ A := le_max_right _ _
  set η_vk : ℝ := δ / (900 * C_vk)
  have hηvk_pos : 0 < η_vk := by positivity
  set X₀ : ℝ := max (max (Real.exp 2) (24 * π / δ)) ((64 / η_vk) ^ 4)
  have hX₀_ge2 : 2 ≤ X₀ := by
    have he2 : (2 : ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
    exact he2.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨A, hA_pos, X₀, hX₀_ge2, fun x y hx hy_lo hy_hi ↦ ?_⟩
  have hx2 : 2 ≤ x := hX₀_ge2.trans hx
  have hx_pos : 0 < x := by linarith only [hx2]
  have hx_e2 : Real.exp 2 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx_24 : 24 * π / δ ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx_vk : (64 / η_vk) ^ 4 ≤ x := (le_max_right _ _).trans hx
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlogx_ge2 : 2 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx_e2
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_ge2]
  have hy_pos : 0 < y := by
    have hprod_pos : 0 < A * Real.sqrt x * Real.log x := mul_pos (mul_pos hA_pos hsx_pos) hlogx_pos
    linarith only [hprod_pos, hy_lo]
  by_cases hy_small : y ≤ x / 100
  · set L : ℝ := (δ / 8) * (y / x)
    have hL_pos : 0 < L := by positivity
    have hL_ub : L ≤ 1 / 1600 := by
      have hyx : y / x ≤ 1 / 100 := by rw [div_le_div_iff₀ hx_pos (by norm_num)]; linarith only [hy_small]
      calc L = (δ / 8) * (y / x) := rfl
        _ ≤ (1 / 16) * (1 / 100) := mul_le_mul (by linarith only [hδ_le_half]) hyx (by positivity) (by norm_num)
        _ = 1 / 1600 := by norm_num
    have hL_100 : L ≤ 1 / 100 := by linarith only [hL_ub]
    have hexpL_sub : Real.exp L - 1 ≤ 2 * L := by
      have h1 := exp_one_sub_le_div hL_pos.le (by linarith only [hL_ub] : L < 1)
      have h2 : L / (1 - L) ≤ 2 * L := by
        rw [div_le_iff₀ (by linarith only [hL_ub] : 0 < 1 - L)]
        nlinarith only [hL_ub, hL_pos]
      linarith only [h1, h2]
    have hxL_ub : x * (Real.exp L - 1) ≤ (δ / 4) * y := by
      calc x * (Real.exp L - 1) ≤ x * (2 * L) := mul_le_mul_of_nonneg_left hexpL_sub hx_pos.le
        _ = (δ / 4) * y := by dsimp only [L]; field_simp [hx_pos.ne']; ring
    set Y₁ : ℝ := x / y
    set Y₂ : ℝ := 3 * π / L
    have hY₁_ge10 : 10 ≤ Y₁ := by
      dsimp only [Y₁]; rw [le_div_iff₀ hy_pos]; linarith only [hy_small, hy_pos]
    have hY₂_eq : Y₂ = (24 * π / δ) * Y₁ := by
      dsimp only [Y₂, Y₁, L]; field_simp [hx_pos.ne', hy_pos.ne', hδ_pos.ne']; ring
    have hY₁₂ : Y₁ ≤ Y₂ := by
      rw [hY₂_eq]
      have h24 : 1 ≤ 24 * π / δ := by
        rw [one_le_div hδ_pos]; linarith only [Real.pi_gt_three, hδ_le_half]
      exact le_mul_of_one_le_left (by positivity) h24
    have hy1_ge1 : 1 ≤ y := by
      have hsx1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr (by linarith only [hx2])
      have h2 : 1 ≤ A * Real.sqrt x := one_le_mul_of_one_le_of_one_le hA1 hsx1
      have h3 : 1 * 2 ≤ (A * Real.sqrt x) * Real.log x :=
        mul_le_mul h2 hlogx_ge2 (by norm_num) (by positivity)
      linarith only [h3, hy_lo]
    have herr_pair : ∀ {a b : ℝ}, x ≤ a → a ≤ b → b ≤ x + 2 * y → b - a ≤ 2 * y →
        |(hannPsi L b - hannPsi L a) - (b - a) * (ExplicitPrimeAbundancy.hannLaplace L 1).re| ≤
          (δ / 2) * y :=
      fun hxa hab hb_ub hba_ub ↦
        shortInterval_hann_pair_bound hRH hδ_pos hδ_le_half rfl hA_bd hx2 hlogx_ge2 hx_24
          hy_pos hy_lo hy_small hy1_ge1 hL_pos hL_100 rfl hY₁_ge10 rfl hY₂_eq hY₁₂ hxa hab hb_ub hba_ub
    have hΦ_le1 : (ExplicitPrimeAbundancy.hannLaplace L 1).re ≤ 1 :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
        (ExplicitPrimeAbundancy.norm_hannLaplace_le_of_re_nonneg hL_pos (by simp)))
    have hΦ_ge : 1 - L / 2 ≤ (ExplicitPrimeAbundancy.hannLaplace L 1).re :=
      ExplicitPrimeAbundancy.one_sub_hannLaplace_one_re_le hL_pos
    have hyx1 : y / x ≤ 1 := (div_le_one hx_pos).mpr hy_hi
    have hL_half : L / 2 ≤ δ / 4 := by
      have hL_eq : L / 2 = (δ / 16) * (y / x) := by dsimp only [L]; ring
      nlinarith only [hL_eq, hyx1, hδ_pos]
    -- Upper bound: `ψ(x + y) - ψ(x) ≤ hannPsi L ((x + y) e^L) - hannPsi L x`
    have hpsi_hi : Chebyshev.psi (x + y) - Chebyshev.psi x ≤ (1 + δ) * y := by
      set b : ℝ := (x + y) * Real.exp L
      have hxb : x ≤ b := by
        have h1 : 1 ≤ Real.exp L := Real.one_le_exp hL_pos.le
        nlinarith only [hx_pos, hy_pos, h1]
      have hexpL_le : Real.exp L ≤ 1 + δ / 4 := by
        have h2L : 2 * L ≤ δ / 4 := by
          have h2L_eq : 2 * L = (δ / 4) * (y / x) := by dsimp only [L]; ring
          nlinarith only [h2L_eq, hyx1, hδ_pos]
        linarith only [hexpL_sub, h2L]
      have hb_diff : b - x = y * Real.exp L + x * (Real.exp L - 1) := by dsimp only [b]; ring
      have hb_diff2 : b - x ≤ (1 + δ / 2) * y := by
        have h1 : y * Real.exp L ≤ y * (1 + δ / 4) := mul_le_mul_of_nonneg_left hexpL_le hy_pos.le
        linarith only [hb_diff, h1, hxL_ub]
      have hb_diff_2y : b - x ≤ 2 * y := by nlinarith only [hb_diff2, hδ_le_half, hy_pos]
      have herr := herr_pair le_rfl hxb (by linarith only [hb_diff_2y]) hb_diff_2y
      have hhann_ub : hannPsi L b - hannPsi L x ≤
          (b - x) * (ExplicitPrimeAbundancy.hannLaplace L 1).re + (δ / 2) * y := by
        linarith only [(abs_le.mp herr).2]
      have hcomp : Chebyshev.psi (x + y) - Chebyshev.psi x ≤ hannPsi L b - hannPsi L x := by
        have h1 := psi_le_hannPsi_mul_exp hL_pos (by linarith only [hx_pos, hy_pos] : 0 < x + y)
        have h2 := hannPsi_le_psi hL_pos hx_pos
        dsimp only [b]; linarith only [h1, h2]
      have hmain : (b - x) * (ExplicitPrimeAbundancy.hannLaplace L 1).re ≤ (1 + δ / 2) * y := by
        have hbx_nn : 0 ≤ b - x := sub_nonneg.mpr hxb
        have h1 : (b - x) * (ExplicitPrimeAbundancy.hannLaplace L 1).re ≤ (b - x) * 1 :=
          mul_le_mul_of_nonneg_left hΦ_le1 hbx_nn
        linarith only [h1, hb_diff2]
      linarith only [hcomp, hhann_ub, hmain]
    -- Lower bound: `hannPsi L (x + y) - hannPsi L (x e^L) ≤ ψ(x + y) - ψ(x)`
    have hpsi_lo : (1 - δ) * y ≤ Chebyshev.psi (x + y) - Chebyshev.psi x := by
      set a : ℝ := x * Real.exp L
      have hax : x ≤ a := le_mul_of_one_le_right hx_pos.le (Real.one_le_exp hL_pos.le)
      have hxa : a ≤ x + y := by
        have hxL_eq : x * Real.exp L - x = x * (Real.exp L - 1) := by ring
        have hdy : (δ / 4) * y ≤ y := by nlinarith only [hδ_le_half, hy_pos]
        dsimp only [a]
        linarith only [hxL_eq, hxL_ub, hdy]
      have hdiff_ge : (1 - δ / 4) * y ≤ (x + y) - a := by
        dsimp only [a]
        linarith only [hxL_ub, show (x + y) - x * Real.exp L = y - x * (Real.exp L - 1) by ring]
      have hxy_a_2y : (x + y) - a ≤ 2 * y := by linarith only [hax, hy_pos]
      have herr := herr_pair hax hxa (by linarith only [hy_pos]) hxy_a_2y
      have hhann_lb : (x + y - a) * (ExplicitPrimeAbundancy.hannLaplace L 1).re - (δ / 2) * y ≤
          hannPsi L (x + y) - hannPsi L a := by
        linarith only [(abs_le.mp herr).1]
      have hcomp : hannPsi L (x + y) - hannPsi L a ≤ Chebyshev.psi (x + y) - Chebyshev.psi x := by
        have h1 := hannPsi_le_psi hL_pos (by linarith only [hx_pos, hy_pos] : 0 < x + y)
        have h2 := psi_le_hannPsi_mul_exp hL_pos hx_pos
        dsimp only [a]; linarith only [h1, h2]
      have hmain : (1 - δ / 2) * y ≤ (x + y - a) * (ExplicitPrimeAbundancy.hannLaplace L 1).re := by
        have hΦ_ge' : 1 - δ / 4 ≤ (ExplicitPrimeAbundancy.hannLaplace L 1).re := by
          linarith only [hΦ_ge, hL_half]
        have hnn2 : 0 ≤ 1 - δ / 4 := by linarith only [hδ_le_half]
        have hprod : (1 - δ / 4) * (1 - δ / 4) * y ≤
            (x + y - a) * (ExplicitPrimeAbundancy.hannLaplace L 1).re := by
          calc (1 - δ / 4) * (1 - δ / 4) * y = ((1 - δ / 4) * y) * (1 - δ / 4) := by ring
            _ ≤ (x + y - a) * (1 - δ / 4) := mul_le_mul_of_nonneg_right hdiff_ge hnn2
            _ ≤ (x + y - a) * (ExplicitPrimeAbundancy.hannLaplace L 1).re :=
                mul_le_mul_of_nonneg_left hΦ_ge' (sub_nonneg.mpr hxa)
        have hsq : 0 ≤ (δ / 4) ^ 2 * y := by positivity
        linarith only [hprod, hsq, show (1 - δ / 4) * (1 - δ / 4) * y = (1 - δ / 2) * y + (δ / 4) ^ 2 * y by ring]
      linarith only [hmain, hhann_lb, hcomp]
    have hδεy : δ * y ≤ ε * y := mul_le_mul_of_nonneg_right hδ_leε hy_pos.le
    rw [abs_le]
    exact ⟨by linarith only [hpsi_lo, hδεy], by linarith only [hpsi_hi, hδεy]⟩
  · -- Case `x / 100 < y ≤ x` using Von Koch
    push Not at hy_small
    have hlog_bd : Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) :=
      (Real.log_le_rpow_div hx_pos.le (by norm_num : (0 : ℝ) < 1 / 8)).trans_eq (by ring)
    have hlog_sq_div : (Real.log x) ^ 2 / Real.sqrt x ≤ η_vk := by
      have hsq : (Real.log x) ^ 2 ≤ 64 * x ^ (1 / 4 : ℝ) := by
        calc (Real.log x) ^ 2 ≤ (8 * x ^ (1 / 8 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hlogx_pos.le hlog_bd 2
          _ = 64 * (x ^ (1 / 8 : ℝ)) ^ 2 := by ring
          _ = 64 * x ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 2; norm_num
      have hx14 : 64 / η_vk ≤ x ^ (1 / 4 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hx_vk (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have h2 : ((64 / η_vk) ^ 4) ^ (1 / 4 : ℝ) = 64 / η_vk := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        rwa [h2] at h1
      have hsqrt_eq : Real.sqrt x = x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; congr 1; norm_num
      calc (Real.log x) ^ 2 / Real.sqrt x
          ≤ (64 * x ^ (1 / 4 : ℝ)) / (x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) :=
            div_le_div₀ (by positivity) hsq (by positivity) (by rw [hsqrt_eq])
        _ = 64 / x ^ (1 / 4 : ℝ) := by
            have hne : x ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
            field_simp [hne]
        _ ≤ 64 / (64 / η_vk) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hx14
        _ = η_vk := by field_simp [hηvk_pos.ne']
    have hxy_2x : x + y ≤ 2 * x := by linarith
    have hsxy : Real.sqrt (x + y) ≤ 2 * Real.sqrt x := by
      calc Real.sqrt (x + y) ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt x := by
            rw [Real.sqrt_mul (by norm_num) x, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlogxy : Real.log (x + y) ≤ 2 * Real.log x := by
      calc Real.log (x + y) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hxy_2x
        _ = Real.log 2 + Real.log x := Real.log_mul two_ne_zero hx_pos.ne'
        _ ≤ 2 * Real.log x := by linarith [Real.log_two_lt_d9]
    have hvk_x := hvk x hx2
    have hvk_xy := hvk (x + y) (by linarith)
    have hbd_xy : C_vk * Real.sqrt (x + y) * (Real.log (x + y)) ^ 2 ≤
        8 * C_vk * Real.sqrt x * (Real.log x) ^ 2 := by
      have hsq : (Real.log (x + y)) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
        have hnn : 0 ≤ Real.log (x + y) := Real.log_nonneg (by linarith)
        calc (Real.log (x + y)) ^ 2 ≤ (2 * Real.log x) ^ 2 := pow_le_pow_left₀ hnn hlogxy 2
          _ = 4 * (Real.log x) ^ 2 := by ring
      calc C_vk * Real.sqrt (x + y) * (Real.log (x + y)) ^ 2
          ≤ C_vk * (2 * Real.sqrt x) * (4 * (Real.log x) ^ 2) := by gcongr
        _ = 8 * C_vk * Real.sqrt x * (Real.log x) ^ 2 := by ring
    have herr_tri : |Chebyshev.psi (x + y) - Chebyshev.psi x - y| ≤
        9 * C_vk * Real.sqrt x * (Real.log x) ^ 2 := by
      have hid : Chebyshev.psi (x + y) - Chebyshev.psi x - y =
          (Chebyshev.psi (x + y) - (x + y)) - (Chebyshev.psi x - x) := by ring
      rw [hid]
      exact (abs_sub _ _).trans (by linarith)
    have herr_y : 9 * C_vk * Real.sqrt x * (Real.log x) ^ 2 ≤ δ * y := by
      have hsx2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      calc 9 * C_vk * Real.sqrt x * (Real.log x) ^ 2
          = 9 * C_vk * ((Real.log x) ^ 2 / Real.sqrt x) * (Real.sqrt x * Real.sqrt x) := by
            field_simp [hsx_pos.ne']
        _ = 9 * C_vk * ((Real.log x) ^ 2 / Real.sqrt x) * x := by rw [hsx2]
        _ ≤ 9 * C_vk * η_vk * x := by gcongr
        _ = δ * (x / 100) := by dsimp only [η_vk]; field_simp [hCvk_pos.ne']; ring
        _ ≤ δ * y := mul_le_mul_of_nonneg_left hy_small.le hδ_pos.le
    exact (herr_tri.trans herr_y).trans (mul_le_mul_of_nonneg_right hδ_leε hy_pos.le)

/-- **Short-interval PNT for Chebyshev's `θ` under RH**: for every `ε > 0`, there exist `A > 0`
and `X₀ ≥ 2` such that for all `x ≥ X₀` and all `y ∈ [A √x log x, x]`,
`|θ(x + y) - θ(x) - y| ≤ ε * y`. -/
theorem exists_shortInterval_theta_asymptotic_of_rh (hRH : RiemannHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x y : ℝ, X₀ ≤ x →
      A * Real.sqrt x * Real.log x ≤ y → y ≤ x →
      |Chebyshev.theta (x + y) - Chebyshev.theta x - y| ≤ ε * y := by
  obtain ⟨A₁, hA₁, X₁, hX₁, hpsi⟩ := exists_shortInterval_psi_asymptotic_of_rh hRH (half_pos hε)
  set A : ℝ := max A₁ 1
  set X₀ : ℝ := max X₁ (Real.exp (900 / (ε * A)))
  have hX₀_ge2 : 2 ≤ X₀ := hX₁.trans (le_max_left _ _)
  refine ⟨A, lt_of_lt_of_le one_pos (le_max_right _ _), X₀, hX₀_ge2, fun x y hx hy_lo hy_hi ↦ ?_⟩
  have hx1 : X₁ ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 ≤ x := hX₀_ge2.trans hx
  have hx_pos : 0 < x := by linarith
  have hA_ge : A₁ ≤ A := le_max_left _ _
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hy_lo₁ : A₁ * Real.sqrt x * Real.log x ≤ y := by
    calc A₁ * Real.sqrt x * Real.log x ≤ A * Real.sqrt x * Real.log x := by gcongr
      _ ≤ y := hy_lo
  have hpsi_bd := hpsi x y hx1 hy_lo₁ hy_hi
  have hx_e : Real.exp (900 / (ε * A)) ≤ x := (le_max_right _ _).trans hx
  have hlog_ge : 900 / (ε * A) ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx_e
  have hA_pos : 0 < A := by positivity
  have h450 : 450 * Real.sqrt x ≤ (ε / 2) * (A * Real.sqrt x * Real.log x) := by
    have hmul : 900 ≤ Real.log x * (ε * A) := (div_le_iff₀ (mul_pos hε hA_pos)).mp hlog_ge
    nlinarith [Real.sqrt_nonneg x]
  have h450_y : 450 * Real.sqrt x ≤ (ε / 2) * y :=
    h450.trans (mul_le_mul_of_nonneg_left hy_lo (by positivity))
  have hy0 : 0 ≤ y := by
    have hprod_nn : 0 ≤ A * Real.sqrt x * Real.log x := by positivity
    linarith
  have hpt1 := psi_sub_theta_le_const_sqrt (by linarith : 1 ≤ x)
  have hpt2 := psi_sub_theta_le_const_sqrt (by linarith : 1 ≤ x + y)
  have hpt1_nn : 0 ≤ Chebyshev.psi x - Chebyshev.theta x := sub_nonneg.mpr (Chebyshev.theta_le_psi x)
  have hpt2_nn : 0 ≤ Chebyshev.psi (x + y) - Chebyshev.theta (x + y) :=
    sub_nonneg.mpr (Chebyshev.theta_le_psi (x + y))
  have hsxy : Real.sqrt (x + y) ≤ 2 * Real.sqrt x := by
    calc Real.sqrt (x + y) ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt x := by
          rw [Real.sqrt_mul (by norm_num) x, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdiff : |(Chebyshev.theta (x + y) - Chebyshev.theta x) -
      (Chebyshev.psi (x + y) - Chebyshev.psi x)| ≤ 450 * Real.sqrt x := by
    rw [abs_le]
    constructor <;> nlinarith
  have htri : |Chebyshev.theta (x + y) - Chebyshev.theta x - y| ≤
      |Chebyshev.psi (x + y) - Chebyshev.psi x - y| +
        |(Chebyshev.theta (x + y) - Chebyshev.theta x) -
          (Chebyshev.psi (x + y) - Chebyshev.psi x)| := by
    have hid : Chebyshev.theta (x + y) - Chebyshev.theta x - y =
        (Chebyshev.psi (x + y) - Chebyshev.psi x - y) +
          ((Chebyshev.theta (x + y) - Chebyshev.theta x) -
            (Chebyshev.psi (x + y) - Chebyshev.psi x)) := by ring
    rw [hid]; exact abs_add_le _ _
  linarith

/-- **Short-interval PNT for prime counting under RH**: for every `ε > 0`, there exist `A > 0`
and `X₀ ≥ 2` such that for all `x ≥ X₀` and all `y ∈ [A √x log x, x]`,
`|#primes((⌊x⌋₊, ⌊x + y⌋₊]) - y / log x| ≤ ε * (y / log x)`. -/
theorem exists_shortInterval_primeCount_asymptotic_of_rh (hRH : RiemannHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x y : ℝ, X₀ ≤ x →
      A * Real.sqrt x * Real.log x ≤ y → y ≤ x →
      |(((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ) - y / Real.log x| ≤
        ε * (y / Real.log x) := by
  set δ : ℝ := min (ε / 4) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨A, hA_pos, X₁, hX₁, htheta⟩ := exists_shortInterval_theta_asymptotic_of_rh hRH hδ_pos
  set X₀ : ℝ := max X₁ (Real.exp (4 * Real.log 2 / δ))
  have hX₀_ge2 : 2 ≤ X₀ := hX₁.trans (le_max_left _ _)
  refine ⟨A, hA_pos, X₀, hX₀_ge2, fun x y hx hy_lo hy_hi ↦ ?_⟩
  have hx1 : X₁ ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 ≤ x := hX₀_ge2.trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hy_pos : 0 < y := by
    have hprod_pos : 0 < A * Real.sqrt x * Real.log x := mul_pos (mul_pos hA_pos hsx_pos) hlogx_pos
    linarith
  have hx_e : Real.exp (4 * Real.log 2 / δ) ≤ x := (le_max_right _ _).trans hx
  have hlog2_div : Real.log 2 / Real.log x ≤ δ / 4 := by
    have hlog_ge : 4 * Real.log 2 / δ ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx_e
    rw [div_le_iff₀ hlogx_pos]
    have hmul := (div_le_iff₀ hδ_pos).mp hlog_ge
    linarith
  set S := (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime
  have hsum_eq : (∑ p ∈ S, Real.log (p : ℝ)) = Chebyshev.theta (x + y) - Chebyshev.theta x :=
    Nat.sum_log_primes_Ioc_floor_eq_theta_sub x hy_pos.le
  have hbounds : ∀ p ∈ S, Real.log x ≤ Real.log (p : ℝ) ∧
      Real.log (p : ℝ) ≤ Real.log x + Real.log 2 := by
    intro p hp
    obtain ⟨hp_prime, hxp, hpxy⟩ := (Nat.mem_primes_Ioc_floor_iff hx_pos.le hy_pos.le).mp hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    refine ⟨Real.log_le_log hx_pos hxp.le, ?_⟩
    calc Real.log (p : ℝ) ≤ Real.log (2 * x) := Real.log_le_log hp_pos (by linarith)
      _ = Real.log 2 + Real.log x := Real.log_mul two_ne_zero hx_pos.ne'
      _ = Real.log x + Real.log 2 := add_comm _ _
  have hsum_lo : (S.card : ℝ) * Real.log x ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum fun p hp ↦ (hbounds p hp).1
  have hsum_hi : ∑ p ∈ S, Real.log (p : ℝ) ≤ (S.card : ℝ) * (Real.log x + Real.log 2) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum fun p hp ↦ (hbounds p hp).2
  have hth := abs_le.mp (htheta x y hx1 hy_lo hy_hi)
  have hcard_hi : (S.card : ℝ) ≤ (1 + ε) * (y / Real.log x) := by
    have h1 : (S.card : ℝ) * Real.log x ≤ (1 + δ) * y := by linarith
    have h2 : (S.card : ℝ) ≤ (1 + δ) * (y / Real.log x) := by
      rw [← mul_div_assoc, le_div_iff₀ hlogx_pos]
      exact h1
    have h3 : (1 + δ) * (y / Real.log x) ≤ (1 + ε) * (y / Real.log x) := by
      gcongr; linarith
    exact h2.trans h3
  have hcard_lo : (1 - ε) * (y / Real.log x) ≤ (S.card : ℝ) := by
    have hden_pos : 0 < Real.log x + Real.log 2 := add_pos hlogx_pos (Real.log_pos one_lt_two)
    have h1 : (1 - δ) * y ≤ (S.card : ℝ) * (Real.log x + Real.log 2) := by linarith
    have h2 : (1 - 2 * δ) * (y / Real.log x) * (Real.log x + Real.log 2) ≤ (1 - δ) * y := by
      have hfactor : (1 - 2 * δ) * (1 + Real.log 2 / Real.log x) ≤ 1 - δ := by
        have h3 : (1 - 2 * δ) * (1 + Real.log 2 / Real.log x) ≤ (1 - 2 * δ) * (1 + δ / 4) := by
          gcongr; linarith
        nlinarith [sq_nonneg δ]
      have hid : (1 - 2 * δ) * (y / Real.log x) * (Real.log x + Real.log 2) =
          (1 - 2 * δ) * (1 + Real.log 2 / Real.log x) * y := by
        field_simp [hlogx_pos.ne']
      rw [hid]
      exact mul_le_mul_of_nonneg_right hfactor hy_pos.le
    have h3 : (1 - 2 * δ) * (y / Real.log x) ≤ (S.card : ℝ) := by nlinarith
    have h4 : (1 - ε) * (y / Real.log x) ≤ (1 - 2 * δ) * (y / Real.log x) := by
      have : 0 ≤ y / Real.log x := by positivity
      gcongr; linarith
    exact h4.trans h3
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Short-interval Prime Number Theorem above $x^{1/2}$ under RH**: assuming `RiemannHypothesis`,
`Nat.IsShortIntervalPrimeAsymptotic θ` holds for every exponent $\theta \in (1/2, 1]$. -/
theorem isShortIntervalPrimeAsymptotic_of_rh (hRH : RiemannHypothesis)
    {θ : ℝ} (hθ : 1 / 2 < θ) (_hθ1 : θ ≤ 1) :
    Nat.IsShortIntervalPrimeAsymptotic θ := by
  intro ε hε
  obtain ⟨A, hA_pos, X₁, hX₁, hbd⟩ := exists_shortInterval_primeCount_asymptotic_of_rh hRH hε
  set η : ℝ := (θ - 1 / 2) / 2
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  set X₀ : ℝ := max X₁ ((A / η) ^ (1 / η))
  have hX₀_ge2 : 2 ≤ X₀ := hX₁.trans (le_max_left _ _)
  refine ⟨X₀, hX₀_ge2, fun x hx y hy_lo hy_hi ↦ ?_⟩
  have hx1 : X₁ ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith [hX₀_ge2.trans hx]
  have hA_rpow : A * Real.sqrt x * Real.log x ≤ x ^ θ := by
    have hlog_le : Real.log x ≤ x ^ η / η := Real.log_le_rpow_div hx_pos.le hη_pos
    have hη_ge : A / η ≤ x ^ η := by
      have h1 := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hx) hη_pos.le
      have hid : ((A / η) ^ (1 / η)) ^ η = A / η := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη_pos.ne', Real.rpow_one]
      rwa [hid] at h1
    have hsplit : x ^ θ = Real.sqrt x * x ^ η * x ^ η := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
      congr 1; dsimp only [η]; ring
    calc A * Real.sqrt x * Real.log x
        ≤ A * Real.sqrt x * (x ^ η / η) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = Real.sqrt x * (A / η) * x ^ η := by ring
      _ ≤ Real.sqrt x * x ^ η * x ^ η := by gcongr
      _ = x ^ θ := hsplit.symm
  exact hbd x y hx1 (hA_rpow.trans hy_lo) hy_hi

end

end MathPapers.CramerPrimeGaps

