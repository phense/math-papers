-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.PhaseDisplacement. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Contacts.BandPrice

/-!
# Comparison of the finite polar with the constant phase at infinity
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {p : ℝ → ℝ} {ν : Measure ℝ} {t T L : ℝ}

theorem Priced.full_budget (hn : Priced ν T L) (hp : Best p) (hT : 1 ≤ T) :
    IntegrableOn (loss (polar ν T) (optimizer p 1)) (Ioc 0 T) ∧
    (∫ t in Ioc 0 T, loss (polar ν T) (optimizer p 1) t) ≤ 8/T := by
  obtain ⟨hm,hf,he⟩ := hp.1.optimizer_law one_pos
  obtain ⟨_,hi,hh⟩ := hn.accounts hm
  have ha := integral_nonneg_of_ae (hn.slack_nonnegative hm)
  have hl := short_lower hn.law zero_le_one hT
  have hu := short_upper hf hT
  have ht := hn.positive
  have hc := log_le_sub_one_of_pos (show 0 < 1+2*π/T by positivity)
  have hb : 2*π/T ≤ 8/T := div_le_div_of_nonneg_right (by linarith [pi_lt_four]) ht.le
  rw [hp.value_eq] at hl
  rw [log_one] at he
  exact ⟨hi,by linarith only [hb,hh,ha,hl,hu,he,hc]⟩

/-- If w is close to i, norming w nearly forces q to be close to -i.
The estimate remains valid when w vanishes. -/
theorem constant_phase (q w : ℂ) {u : ℝ} (hq : ‖q‖ = 1) (hu : 0 ≤ u)
    (he : 2*(‖w‖-(q*w).re) ≤ u^2) :
    ‖q+Complex.I‖ ≤ 2*‖w-Complex.I‖+u := by
  have ha := abs_norm_sub_norm_le w Complex.I
  rw [Complex.norm_I] at ha
  have hb := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hb
  have hc := square_distance 1 (q*w)
  rw [Complex.ofReal_one,norm_mul,hq,one_mul] at hc
  have hd : ‖q*w-1‖ ≤ ‖w-Complex.I‖+u := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hb,hc,he,mul_nonneg (norm_nonneg (w-Complex.I)) hu]
  have hh := norm_sub_le_norm_sub_add_norm_sub (q*Complex.I) (q*w) 1
  have hi : q*Complex.I-1 = (q+Complex.I)*Complex.I := by
    rw [add_mul,Complex.I_mul_I,sub_eq_add_neg]
  rw [hi,norm_mul,Complex.norm_I,mul_one,← mul_sub,norm_mul,hq,one_mul,
    norm_sub_rev Complex.I w] at hh
  linarith only [hh,hd]

theorem phase_displacement (hn : Priced ν T L) (hp : Best p) (ht : t ∈ Ioc 0 T) :
    ‖polar ν T t+Complex.I‖ ≤ 2*‖hat p (1/first (smooth p)*t)‖ +
      t*(4/T + T*loss (polar ν T) (optimizer p 1) t) := by
  let z := charFun (optimizer p 1) t
  let r := 1/first (smooth p)
  let b := first p * (r*t)
  let e := loss (polar ν T) (optimizer p 1) t
  have hm := hp.1.smooth_window.first_pos
  have hr : 0 < r := one_div_pos.mpr hm
  have hr' : r ≤ 8 := (div_le_iff₀ hm).mpr (by linarith only [hp.mean_lower])
  have ht' := ht.1
  have hT := hn.positive
  have hb : 0 < b := mul_pos hp.1.first_pos (mul_pos hr ht')
  have hb' : b ≤ 8*t := (mul_le_of_le_one_left (mul_pos hr ht').le
    hp.1.first_le).trans (mul_le_mul_of_nonneg_right hr' ht'.le)
  have he : 0 ≤ e := (polar_screen hn.law hT le_rfl).loss_nonneg _ ht'
  have hu : 16*e ≤ (4/T+T*e)^2 := by
    have hh : 4/T*(T*e) = 4*e := by field_simp
    linarith only [hh,sq_nonneg (4/T-T*e)]
  have hw : ‖(b:ℂ)*z-Complex.I‖ = ‖hat p (r*t)‖ := by
    have hi : (b:ℂ)*z = Complex.I*(1-hat p (r*t)) := by
      unfold z
      rw [optimizer,dilate,charFun_map_mul]
      exact hp.1.transform _
    rw [hi,← mul_sub_one,sub_right_comm,sub_self,zero_sub,norm_mul,Complex.norm_I,
      one_mul,norm_neg]
  change ‖polar ν T t+Complex.I‖ ≤ 2*‖hat p (r*t)‖+t*(4/T+T*e)
  rw [← hw]
  apply constant_phase _ _ (polar_norm ν ht.2) (by positivity)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,
    mul_left_comm (polar ν T t) (b:ℂ),Complex.re_ofReal_mul,← mul_sub]
  have hh : ‖z‖-(polar ν T t*z).re = t*e := (mul_div_cancel₀ _ ht'.ne').symm
  rw [hh,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right hb' (mul_nonneg ht'.le he),
    mul_le_mul_of_nonneg_left hu (sq_nonneg t)]

end Cutoff

end MathPapers.FiniteBandFourierOptimization
