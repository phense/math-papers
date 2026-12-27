-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.Pairing. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Variation

/-!
# Two elementary Fourier pairings
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

variable {σ ν μ : Measure ℝ} {F : ℝ → ℂ} {u : ℝ → ℝ}

theorem integrable_back_mul (hF : Integrable F) (hu : Integrable u) :
    Integrable (fun x ↦ back F x * u x) :=
  hu.bdd_mul (continuous_back hF).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact back_bound F x)

theorem integrable_char_mul [IsProbabilityMeasure σ] (hF : Integrable F) (a : ℝ) :
    Integrable (fun t ↦ charFun σ (a*t) * F t) :=
  hF.bdd_mul (continuous_charFun.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ norm_charFun_le_one _)

/-- The inverse transform of a product is the average of translates. -/
theorem back_char_mul [IsFiniteMeasure σ] (hF : Integrable F) (a x : ℝ) :
    back (fun t ↦ charFun σ (a*t) * F t) x = ∫ y, back F (x-a*y) ∂σ := by
  let G (t y : ℝ) := wave (-t) (x-a*y) * F t
  have hi : Integrable (Function.uncurry G) (volume.prod σ) := by
    refine (hF.norm.mul_prod (integrable_const (1 : ℝ))).mono'
      (AEStronglyMeasurable.mul ?_ hF.aestronglyMeasurable.comp_fst)
      (ae_of_all _ fun z ↦ by simp [Function.uncurry, G])
    unfold wave
    fun_prop
  have he (t : ℝ) : wave (-t) x * (charFun σ (a*t) * F t) = ∫ y, G t y ∂σ := by
    have hc : charFun σ (a*t) = ∫ y, wave (a*t) y ∂σ := charFun_apply_real _
    rw [hc, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [G]
    rw [← mul_assoc, sub_eq_add_neg, wave_add]
    unfold wave
    push_cast
    ring_nf
  simp only [back, he]
  rw [integral_integral_swap hi, integral_div]
  exact congrArg (· / (2*π)) (integral_re hi.integral_prod_right).symm

theorem back_char_conj [IsFiniteMeasure σ] (hF : Integrable F) (x : ℝ) :
    back (fun t ↦ conj (charFun σ t) * F t) x = ∫ y, back F (x+y) ∂σ := by
  simpa only [neg_one_mul, charFun_neg, sub_neg_eq_add] using
    back_char_mul (σ := σ) hF (-1) x

theorem integrable_char_conj [IsProbabilityMeasure σ] (hF : Integrable F) :
    Integrable (fun t ↦ conj (charFun σ t) * F t) := by
  simpa only [neg_one_mul, charFun_neg] using integrable_char_mul (σ := σ) hF (-1)

/-- This version of Parseval uses two absolutely convergent integrals. -/
theorem hat_pair (hF : Integrable F) (hu : Integrable u) :
    (∫ t, (conj (F t) * hat u t).re) = 2*π * ∫ x, back F x * u x := by
  let G (t x : ℝ) := wave (-t) x * F t * (u x : ℂ)
  have hi : Integrable (Function.uncurry G) (volume.prod volume) := by
    refine (hF.norm.mul_prod hu.norm).mono'
      (AEStronglyMeasurable.mul (AEStronglyMeasurable.mul ?_ hF.aestronglyMeasurable.comp_fst)
        hu.ofReal.aestronglyMeasurable.comp_snd)
      (ae_of_all _ fun z ↦ by simp [Function.uncurry, G])
    unfold wave
    fun_prop
  have he (t : ℝ) : (conj (F t) * hat u t).re = (∫ x, G t x).re := by
    rw [← Complex.conj_re (conj _ * _), map_mul, starRingEnd_self_apply, ← hat_neg,
      hat, ← integral_const_mul]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x ↦ by unfold G; ring)
  have hh (x : ℝ) : 2*π * (back F x * u x) = (∫ t, G t x).re := by
    unfold G back
    rw [integral_mul_const, Complex.re_mul_ofReal, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  rw [← integral_const_mul]
  simp only [he, hh]
  exact (integral_re hi.integral_prod_left).trans
    ((congrArg Complex.re (integral_integral_swap hi)).trans (integral_re hi.integral_prod_right).symm)

end MathPapers.FiniteBandFourierOptimization
