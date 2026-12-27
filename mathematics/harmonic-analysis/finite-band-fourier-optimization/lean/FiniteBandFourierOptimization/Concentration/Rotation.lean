-- SPDX-License-Identifier: CC-BY-4.0
-- The rotation inequality is adapted from Peter Hense, SmoothingResearch.ScreenMoment.
-- See PROVENANCE.md. The half-turn and real-part estimates below are specific to this proof.
module

public import FiniteBandFourierOptimization.Duality.Loss

/-!
# Two tests separated by half a turn at the edge of the band
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter

namespace MathPapers.FiniteBandFourierOptimization.Fejer

open Plane

theorem rotation_loss (z M w : ℂ) (hm : ‖M‖ ≤ 1) (hw : ‖w‖ = 1) :
    ‖w-1‖^2 * ‖z‖ ≤ 4*((‖z‖-(M*z).re)+(‖z‖-(w*M*z).re)) := by
  have he : ‖w+1‖^2 + ‖w-1‖^2 = 4 := by
    have hh := Complex.sq_norm_sub_sq_re w
    rw [hw] at hh
    simp only [Cubic.norm_sq,Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,
      add_zero,Complex.sub_re,Complex.sub_im,sub_zero]
    linarith
  have hb : (M*z).re+(w*M*z).re ≤ ‖w+1‖ * ‖z‖ := by
    rw [← Complex.add_re,← add_mul,← one_add_mul w M,add_comm 1 w]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hm) (norm_nonneg _)
  have hc : ‖w-1‖^2 ≤ 4*(2-‖w+1‖) := by linarith [sq_nonneg (‖w+1‖-2)]
  linarith only [hb,mul_le_mul_of_nonneg_right hc (norm_nonneg z)]

theorem half_turn {T t : ℝ} (ht : t ∈ Ioc 0 T) :
    2*(t/T) ≤ ‖wave t (π/T)-1‖ := by
  have hp := ht.1.trans_le ht.2
  have h := le_sin_mul (div_nonneg ht.1.le hp.le) ((div_le_one hp).mpr ht.2)
  have he := square_distance 1 (wave t (π/T))
  have hc : (wave t (π/T)).re = 1 - 2*sin (π/2*(t/T))^2 := by
    rw [wave, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re,
      show t*(π/T) = 2*(π/2*(t/T)) by ring, cos_two_mul_eq_one_sub]
  rw [Complex.ofReal_one, wave_norm, hc] at he
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [he, pow_le_pow_left₀ (div_nonneg ht.1.le hp.le) h 2]

/-- The sum of the two deficits is at least the squared relative frequency times the modulus. -/
theorem rotation_budget {z q w : ℂ} {u H : ℝ}
    (hq : ‖q‖ ≤ 1) (hw : ‖w‖ = 1) (hu : 0 < u) (hf : 2*u ≤ ‖w-1‖)
    (he : (‖z‖-(q*z).re)+(‖z‖-(w*q*z).re) = u*H) :
    u*‖z‖ ≤ H ∧ |(q*z).im| ≤ 3/2*H := by
  have hd := rotation_loss z q w hq hw
  rw [he] at hd
  have hz : u*‖z‖ ≤ H := by
    apply le_of_mul_le_mul_left _ hu
    linarith only [hd, mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hf 2) (norm_nonneg z)]
  have hn := (mul_nonneg hu.le (norm_nonneg _)).trans hz
  have ha : ‖q*z‖ ≤ ‖z‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hq
  have hb : (w*q*z).re ≤ ‖z‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rwa [mul_assoc, norm_mul w, hw, one_mul]
  have hc : ‖z‖-(q*z).re ≤ u*H := by linarith only [hb, he]
  have hx : (q*z).im^2 ≤ 2*H^2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) ha 2
    rw [Cubic.norm_sq] at hh
    linarith only [hh, sq_nonneg (‖z‖-(q*z).re), mul_le_mul_of_nonneg_left hc (norm_nonneg z),
      mul_le_mul_of_nonneg_right hz hn]
  refine ⟨hz, le_of_sq_le_sq ?_ (by positivity)⟩
  rw [sq_abs]
  linarith only [hx, sq_nonneg H]

/-- The real part is small up to a quadratic term. Its sign after averaging comes
from the law of the sum of two independent copies. -/
theorem real_control {z q w : ℂ} {u H y : ℝ}
    (hz : ‖z‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hw : ‖w‖ = 1)
    (hu : 0 < u) (hf : 2*u ≤ ‖w-1‖)
    (he : (‖z‖-(q*z).re)+(‖z‖-(w*q*z).re) = u*H)
    (hc : ‖q-(-Complex.I)‖ ≤ 2*π*u + 2*y) :
    2*|z.re| + (z^2).re ≤ 32*H + 16*y^2 := by
  obtain ⟨ha,hb⟩ := rotation_budget hq hw hu hf he
  have hn := (mul_nonneg hu.le (norm_nonneg _)).trans ha
  have hd : |z.re| ≤ |(q*z).im| + (2*π*u+2*y)*‖z‖ := by
    have hh := Complex.abs_im_le_norm ((q-(-Complex.I))*z)
    rw [norm_mul, sub_mul, Complex.sub_im, neg_mul, Complex.neg_im, Complex.I_mul_im] at hh
    have hk := abs_sub_le ((q*z).im+z.re) 0 (q*z).im
    rw [add_sub_cancel_left, sub_zero, zero_sub, abs_neg] at hk
    rw [sub_neg_eq_add] at hh
    linarith only [hk,hh.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg z))]
  have hf' : |z.re| ≤ 8*H + 4*y^2 + ‖z‖^2/4 := by
    linarith only [hb, hd, mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*π),
      mul_le_mul_of_nonneg_right pi_lt_d2.le hn, sq_nonneg (2*y-‖z‖/2), hn]
  have hr := pow_le_of_le_one (abs_nonneg _) ((Complex.abs_re_le_norm z).trans hz)
    (by decide : (2:ℕ) ≠ 0)
  rw [sq_abs] at hr
  rw [Cubic.norm_sq] at hf'
  rw [sq, Complex.mul_re]
  linarith only [hf',hr]

end MathPapers.FiniteBandFourierOptimization.Fejer
