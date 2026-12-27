-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.Angular. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Cost
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Angular Fourier transforms

The positive sign matches `charFun`. We make the scale factor in inversion
explicit and use only the integral version at continuity points.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

def wave (t x : ℝ) : ℂ := Complex.exp (t * (x : ℂ) * Complex.I)

@[simp] theorem wave_norm (t x : ℝ) : ‖wave t x‖ = 1 := by
  rw [wave, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

@[simp] theorem wave_zero (t : ℝ) : wave t 0 = 1 := by simp [wave]

theorem wave_add (t x y : ℝ) : wave t (x+y) = wave t x * wave t y := by
  simp [wave, mul_add, add_mul, Complex.exp_add]

theorem wave_conj (t x : ℝ) : conj (wave t x) = wave (-t) x := by
  simp [wave, ← Complex.exp_conj]

theorem wave_flip (t x : ℝ) : wave (-t) x = wave t (-x) := by
  simp [wave]

theorem integrable_wave_mul {f : ℝ → ℂ} (hf : Integrable f) (t : ℝ) :
    Integrable (fun x ↦ wave t x * f x) := by
  refine hf.norm.mono' (AEStronglyMeasurable.mul ?_ hf.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by simp)
  unfold wave
  fun_prop

def hat (f : ℝ → ℝ) (t : ℝ) : ℂ := ∫ x, wave t x * f x

def back (F : ℝ → ℂ) (x : ℝ) : ℝ :=
  (∫ t, wave (-t) x * F t).re / (2*π)

theorem hat_neg (f : ℝ → ℝ) (t : ℝ) : hat f (-t) = conj (hat f t) := by
  simp [hat, ← integral_conj, wave_conj]

theorem hat_zero (f : ℝ → ℝ) : hat f 0 = (∫ x, f x : ℝ) := by
  simp [hat, wave]
  exact integral_ofReal (𝕜 := ℂ)

theorem hat_sub {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    hat (f-g) t = hat f t - hat g t := by
  simp only [hat, Pi.sub_apply, Complex.ofReal_sub, mul_sub]
  exact integral_sub (integrable_wave_mul hf.ofReal t) (integrable_wave_mul hg.ofReal t)

theorem hat_congr {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) : hat f = hat g := by
  funext t
  exact integral_congr_ae (h.mono fun x hx ↦ by simp only [hx])

theorem hat_bound (f : ℝ → ℝ) (t : ℝ) : ‖hat f t‖ ≤ ∫ x, |f x| := by
  simpa [hat, Real.norm_eq_abs] using
    (norm_integral_le_integral_norm fun x : ℝ ↦ wave t x * (f x : ℂ))

theorem hat_rescale (f : ℝ → ℝ) (t : ℝ) :
    hat f ((2*π)*t) = 𝓕⁻ (fun x ↦ (f x : ℂ)) t := by
  rw [Real.fourierInv_eq', hat]
  congr 1
  funext x
  rw [smul_eq_mul, wave, real_inner_comm, Real.inner_apply]
  push_cast
  ring_nf

theorem continuous_hat {f : ℝ → ℝ} (hf : Integrable f) : Continuous (hat f) := by
  unfold hat
  refine continuous_of_dominated (bound := fun x ↦ |f x|) ?_ ?_ hf.abs ?_
  · exact fun t ↦ (integrable_wave_mul hf.ofReal t).aestronglyMeasurable
  · exact fun t ↦ ae_of_all _ fun x ↦ by simp
  · exact ae_of_all _ fun x ↦ by unfold wave; fun_prop

theorem continuous_back {F : ℝ → ℂ} (hF : Integrable F) : Continuous (back F) := by
  have hc : Continuous (fun x : ℝ ↦ ∫ t : ℝ, wave (-t) x * F t) := by
    refine continuous_of_dominated (bound := fun t ↦ ‖F t‖) ?_ ?_ hF.norm ?_
    · exact fun x ↦ (show AEStronglyMeasurable (fun t ↦ wave (-t) x) volume from
        by unfold wave; fun_prop).mul hF.aestronglyMeasurable
    · exact fun x ↦ ae_of_all _ fun t ↦ by simp
    · exact ae_of_all _ fun t ↦ by unfold wave; fun_prop
  exact (Complex.continuous_re.comp hc).div_const _

/-- Exact change of convention in the inverse transform at every continuity point. -/
theorem back_hat {f : ℝ → ℝ} (hf : Integrable f) (hF : Integrable (hat f))
    {x : ℝ} (hx : ContinuousAt f x) : back (hat f) x = f x := by
  have hi : Integrable (𝓕 (fun x ↦ (f x : ℂ))) := by
    have hh := (integrable_comp_mul_left_iff _ (show (2:ℝ)*π ≠ 0 by positivity)).mpr hF
    simpa only [Function.comp_def, hat_rescale, Real.fourierInv_eq_fourier_neg, neg_neg]
      using hh.comp_neg
  have hv := (show Integrable (fun x ↦ (f x : ℂ)) from hf.ofReal).fourier_fourierInv_eq
    hi (v := x) (Complex.continuous_ofReal.continuousAt.comp hx)
  rw [Real.fourier_real_eq_integral_exp_smul] at hv
  have he : (∫ t, wave (-t) x * hat f t) = (2*π) • (f x : ℂ) := by
    have h := Measure.integral_comp_mul_left (fun t ↦ wave (-t) x * hat f t) (2*π)
    rw [abs_of_pos (by positivity : 0 < ((2:ℝ)*π)⁻¹)] at h
    rw [← inv_smul_eq_iff₀ (by positivity : (2:ℝ)*π ≠ 0), ← h, ← hv]
    congr 1
    funext t
    rw [hat_rescale, smul_eq_mul, wave]
    push_cast
    ring_nf
  rw [back, he, Complex.real_smul, Complex.mul_re]
  simp

end MathPapers.FiniteBandFourierOptimization
