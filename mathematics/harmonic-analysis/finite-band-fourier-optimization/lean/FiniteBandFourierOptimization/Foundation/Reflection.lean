-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.Reflection. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Angular

/-!
# Reflection and inverse transforms
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

theorem ae_ne_zero : ∀ᵐ t : ℝ, t ≠ 0 := by
  rw [ae_iff]
  simp

theorem integrable_of_pos_norm {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume)
    (hp : IntegrableOn f (Ioi 0)) (he : ∀ t, ‖f (-t)‖ = ‖f t‖) : Integrable f := by
  have hi := (hp.integrable_indicator measurableSet_Ioi).norm
  refine (integrable_norm_iff hf).mp ((hi.add hi.comp_neg).congr ?_)
  filter_upwards [ae_ne_zero] with t ht
  rcases ht.lt_or_gt with h | h
  · simp [Set.indicator, h, h.not_gt, he]
  · simp [Set.indicator, h, h.not_gt]

theorem integral_even_half {f : ℝ → ℝ} (hf : Integrable f)
    (he : ∀ t, f (-t) = f t) :
    (∫ t, f t) = 2 * ∫ t in Ioi 0, f t := by
  have hi := hf.integrableOn (s := Ioi 0) |>.integrable_indicator measurableSet_Ioi
  rw [← integral_indicator measurableSet_Ioi, two_mul]
  conv_rhs => rhs; rw [← integral_neg_eq_self _ volume]
  rw [← integral_add hi hi.comp_neg]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero] with t ht
  rcases ht.lt_or_gt with h | h
  · simp [Set.indicator, h, h.not_gt, he]
  · simp [Set.indicator, h, h.not_gt]

theorem inverse_integrable {F : ℝ → ℂ} (hF : Integrable F) (x : ℝ) :
    Integrable (fun t ↦ wave (-t) x * F t) := by
  refine hF.norm.mono' (AEStronglyMeasurable.mul ?_ hF.aestronglyMeasurable)
    (ae_of_all _ fun t ↦ by simp)
  unfold wave
  fun_prop

theorem back_bound (F : ℝ → ℂ) (x : ℝ) :
    |back F x| ≤ (∫ t, ‖F t‖) / (2*π) := by
  rw [back, abs_div, abs_of_pos (by positivity : 0 < 2 * π)]
  refine div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans ?_) (by positivity)
  simpa using (norm_integral_le_integral_norm fun t ↦ wave (-t) x * F t)

theorem back_sub {F G : ℝ → ℂ} (hF : Integrable F) (hG : Integrable G) (x : ℝ) :
    back (F-G) x = back F x - back G x := by
  simp only [back, Pi.sub_apply, mul_sub]
  rw [integral_sub (inverse_integrable hF x) (inverse_integrable hG x), Complex.sub_re, sub_div]

theorem back_even {F : ℝ → ℂ} (he : ∀ t, F (-t) = F t) (x : ℝ) :
    back F (-x) = back F x := by
  unfold back
  conv_lhs => arg 1; arg 1; rw [← integral_neg_eq_self _ volume]
  simp only [neg_neg, he, ← wave_flip]

theorem back_zero {F : ℝ → ℂ} (hF : Integrable F) :
    2*π * back F 0 = ∫ t, (F t).re := by
  simp only [back, wave_zero, one_mul]
  rw [mul_div_cancel₀ _ (by positivity : 2*π ≠ 0)]
  exact (integral_re hF).symm

end MathPapers.FiniteBandFourierOptimization
