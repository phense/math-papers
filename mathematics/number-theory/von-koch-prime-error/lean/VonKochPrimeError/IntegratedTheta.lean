module

public import VonKochPrimeError.Signed
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSums
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# An integrated prime bias starting at two

This proves the forward sign in Johnston, Theorem 1.2 (arXiv:2201.06184).
Subtract the integrated explicit formula at two. This cancels the
logarithmic derivative at minus one. The only prime list needed here is
the list through four. A tangent bound for the logarithm handles the
prime squares on the rest of the half-line.
-/

@[expose] public section
open Real Set Filter MeasureTheory Chebyshev
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

private lemma log_six : log 6 ≤ 19/10 := by
  rw [show (6:ℝ) = 2*2*(3/2) by norm_num,log_mul (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num)]
  linarith [log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2)]

private lemma theta_small {t : ℝ} (ht : t ≤ 4) : theta t ≤ 2 := by
  refine (theta_mono ht).trans ?_
  have he : theta 4 = log 2 + log 3 := by
    rw [theta_eq_sum_primesLE]
    norm_num [show (4:ℕ).primesLE = {2,3} by decide]
  rw [he,← log_mul (by norm_num) (by norm_num),show (2:ℝ)*3 = 6 by norm_num]
  linarith [log_six]

private lemma affine_bias {x : ℝ} (hx : 0 ≤ x) :
    √x/2 - 2 ≤ psi x - theta x := by
  have hh := psi_sub_theta_ge_psi_add_psi_add_psi hx
  rw [← one_div,← sqrt_eq_rpow] at hh
  have hl := log_le_sub_one_of_pos (by positivity : 0 < (√x+2)/6)
  rw [log_div (by positivity) (by norm_num)] at hl
  have hs : (69/100:ℝ)*√x ≤ log 2*√x :=
    mul_le_mul_of_nonneg_right (by linarith [log_two_gt_d9]) (sqrt_nonneg x)
  linarith [log_two_lt_d9,psi_ge' (sqrt_nonneg x),log_six,sqrt_nonneg x,
    psi_nonneg (x ^ (3:ℝ)⁻¹),psi_nonneg (x ^ (7:ℝ)⁻¹)]

/-- A lower bound for the integrated prime powers valid from zero. -/
theorem square_integral {x : ℝ} (hx : 0 ≤ x) :
    7/40 * (x * √x) - x ≤ (∫ t in (0:ℝ)..x, psi t) - (∫ t in (0:ℝ)..x, theta t) := by
  have hhalf : x/2 ≤ x := by linarith
  have hi (a : ℝ) : IntervalIntegrable (fun t => psi t - theta t) volume a x :=
    psi_mono.intervalIntegrable.sub theta_mono.intervalIntegrable
  have hh : (∫ _t in x/2..x, 7/20 * √x - 2) ≤ (∫ t in x/2..x, psi t - theta t) := by
    refine intervalIntegral.integral_mono_on hhalf intervalIntegrable_const (hi _) ?_
    intro t ht
    have ht₀ : 0 ≤ t := by linarith [ht.1]
    have hs : 7/10 * √x ≤ √t := by
      rw [Real.le_sqrt (by positivity) ht₀]
      nlinarith [ht.1,sq_sqrt hx]
    linarith [affine_bias ht₀]
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 x)] (fun t => psi t - theta t) :=
    Eventually.of_forall fun t => sub_nonneg.mpr (theta_le_psi t)
  rw [← intervalIntegral.integral_sub psi_mono.intervalIntegrable theta_mono.intervalIntegrable]
  refine le_trans ?_ (hh.trans
    (intervalIntegral.integral_mono_interval (by positivity) hhalf le_rfl hn (hi 0)))
  rw [intervalIntegral.integral_const,smul_eq_mul]
  exact le_of_eq (by ring)

private lemma psi_two : (∫ t in (0:ℝ)..2, psi t) = 0 := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2),integral_Ioc_eq_integral_Ioo]
  exact setIntegral_eq_zero_of_forall_eq_zero fun _ ht => psi_eq_zero_of_lt_two ht.2

private lemma centered_difference (rh : RiemannHypothesis) {x : ℝ} (hx : 4 ≤ x) :
    (∫ t in (0:ℝ)..x, psi t) - x^2/2 + 2 ≤
      x*√x/20 - 9/5*(x-2) + 33/20 := by
  have h₀ := (abs_le.mp (primitive_centered rh (by norm_num : (2:ℝ) ≤ 2))).1
  rw [psi_two] at h₀
  have h₁ := (abs_le.mp (primitive_centered rh (by linarith : 2 ≤ x))).2
  have h₂ : (9:ℝ)/5*(x-2) ≤ log (2*π)*(x-2) :=
    mul_le_mul_of_nonneg_right (by linarith [ExplicitPrimeAbundancy.log_two_pi_gt]) (by linarith)
  have h₃ : √(2:ℝ) ≤ 3/2 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h₄ : 2/x ≤ 1/2 := (div_le_iff₀ (by linarith : 0 < x)).mpr (by linarith)
  linarith [mul_nonneg (by linarith : 0 ≤ x) (sqrt_nonneg x)]

/-- A quantitative form of the integrated sign, starting at four. -/
theorem theta_saving (rh : RiemannHypothesis) {x : ℝ} (hx : 4 ≤ x) :
    (∫ t in (0:ℝ)..x, theta t) - x^2/2 + 2 ≤ -(x*√x/10) := by
  have hc := centered_difference rh hx
  have hx₀ : 0 ≤ x := by linarith
  rcases le_or_gt x 8 with h|h
  · have hs : √x ≤ 3 := (sqrt_le_left (by norm_num)).mpr (by linarith)
    have ht := intervalIntegral.integral_mono_on (μ := volume) hx₀
      theta_mono.intervalIntegrable psi_mono.intervalIntegrable (fun t _ => theta_le_psi t)
    linarith [mul_le_mul_of_nonneg_left hs hx₀]
  · linarith [square_integral hx₀,mul_nonneg hx₀ (sqrt_nonneg x)]

lemma theta_two : (∫ t in (0:ℝ)..2, theta t) = 0 := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2),integral_Ioc_eq_integral_Ioo]
  exact setIntegral_eq_zero_of_forall_eq_zero fun _ ht => theta_eq_zero_of_lt_two ht.2

private lemma theta_four {x : ℝ} (hl : 2 ≤ x) (hr : x ≤ 4) :
    (∫ t in (0:ℝ)..x, theta t) ≤ 2*(x-2) := by
  have he := intervalIntegral.integral_mono_on (μ := volume) hl theta_mono.intervalIntegrable
    intervalIntegrable_const (fun _ ht => theta_small (ht.2.trans hr))
  rw [intervalIntegral.integral_const,smul_eq_mul] at he
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (show IntervalIntegrable theta volume 0 2 from theta_mono.intervalIntegrable)
    theta_mono.intervalIntegrable,theta_two]
  linarith

theorem theta_integral_eq {x : ℝ} :
    (∫ t in (2:ℝ)..x, theta t - t) = (∫ t in (0:ℝ)..x, theta t) - x^2/2 + 2 := by
  rw [intervalIntegral.integral_sub (g := fun t : ℝ => t) theta_mono.intervalIntegrable
    (continuous_id.intervalIntegrable _ _),integral_id,
    ← intervalIntegral.integral_add_adjacent_intervals
      (show IntervalIntegrable theta volume 0 2 from theta_mono.intervalIntegrable)
      theta_mono.intervalIntegrable,theta_two]
  ring

theorem theta_negative (rh : RiemannHypothesis) {x : ℝ} (hx : 2 < x) :
    (∫ t in (2:ℝ)..x, theta t - t) < 0 := by
  rw [theta_integral_eq]
  rcases le_or_gt 4 x with h|h
  · have hx₀ : 0 < x := by linarith
    exact (theta_saving rh h).trans_lt (neg_neg_of_pos (by positivity))
  · nlinarith [theta_four hx.le h.le,sq_pos_of_pos (sub_pos.mpr hx)]

theorem theta_gap (rh : RiemannHypothesis) {x : ℝ} (hx : 2 ≤ x) :
    x * √x / 10 ≤ x^2/2 - (∫ t in (0:ℝ)..x, theta t) := by
  rcases le_or_gt 4 x with h|h
  · linarith [theta_saving rh h]
  · have hs : √x ≤ 2 := (sqrt_le_left (by norm_num)).mpr (by linarith)
    nlinarith [theta_four hx h.le,sq_nonneg (x-4)]

end
end MathPapers.VonKochPrimeError.Single
