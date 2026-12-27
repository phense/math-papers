-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.Square. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Pairing
public import TauCeti.Analysis.Fourier.LpSpace

/-!
# Plancherel with angular frequency

The only bridge between integral and Hilbert-space transforms is Tau Ceti's
`Integrable.coeFn_fourier_toLp`. The factor of 2π is retained in the type.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

structure Both (f : ℝ → ℝ) : Prop where
  l1 : Integrable f
  l2 : MemLp f 2

variable {f g : ℝ → ℝ}

theorem Both.sub (hf : Both f) (hg : Both g) : Both (f-g) :=
  ⟨hf.l1.sub hg.l1, hf.l2.sub hg.l2⟩

theorem Both.reflect (hf : Both f) (x : ℝ) : Both (fun y ↦ f (x-y)) := by
  refine ⟨hf.l1.comp_sub_left x, (memLp_two_iff_integrable_sq_norm
    (hf.l1.comp_sub_left x).aestronglyMeasurable).mpr ?_⟩
  exact hf.l2.norm.integrable_sq.comp_sub_left x

theorem Both.hat_two (hf : Both f) : MemLp (hat f) 2 := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_hat hf.l1).aestronglyMeasurable,
    ← integrable_comp_mul_left_iff _ (show (2:ℝ)*π ≠ 0 by positivity)]
  have he : MemLp (fun x ↦ (f x : ℂ)) 2 := hf.l2.ofReal
  simpa only [hat_rescale, Real.fourierInv_eq_fourier_neg] using
    (hf.l1.ofReal.memLp_fourier_two he).norm.integrable_sq.comp_neg

theorem Both.hat_product (hf : Both f) (hg : Both g) :
    Integrable (fun t ↦ hat f t * conj (hat g t)) :=
  hf.hat_two.integrable_mul hg.hat_two.star

private theorem parseval_standard (hf : Both f) (hg : Both g) :
    (∫ t, 𝓕 (fun x ↦ (f x : ℂ)) t * conj (𝓕 (fun x ↦ (g x : ℂ)) t)) =
      (∫ x, f x * g x : ℝ) := by
  have hf' : MemLp (fun x ↦ (f x : ℂ)) 2 := hf.l2.ofReal
  have hg' : MemLp (fun x ↦ (g x : ℂ)) 2 := hg.l2.ofReal
  have h := Lp.inner_fourier_eq (hg'.toLp _) (hf'.toLp _)
  rw [L2.inner_def, L2.inner_def] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [hf.l1.ofReal.coeFn_fourier_toLp hf',
      hg.l1.ofReal.coeFn_fourier_toLp hg'] with t ht hu
    rw [RCLike.inner_apply, ht, hu]
  · refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (f := fun x ↦ f x * g x))
    refine integral_congr_ae ?_
    filter_upwards [hf'.coeFn_toLp, hg'.coeFn_toLp] with x hx hy
    rw [RCLike.inner_apply, hx, hy, Complex.conj_ofReal]
    exact (Complex.ofReal_mul _ _).symm

theorem Both.parseval (hf : Both f) (hg : Both g) :
    (∫ t, hat f t * conj (hat g t)) = ((2*π : ℝ) : ℂ) * (∫ x, f x * g x : ℝ) := by
  have hh := Measure.integral_comp_mul_left (fun t ↦ hat f t * conj (hat g t)) (2*π)
  simp only [hat_rescale, Real.fourierInv_eq_fourier_neg] at hh
  rw [abs_of_pos (by positivity : 0 < ((2:ℝ)*π)⁻¹),
    integral_neg_eq_self (fun t ↦
      𝓕 (fun x ↦ (f x : ℂ)) t * conj (𝓕 (fun x ↦ (g x : ℂ)) t)) volume,
    parseval_standard hf hg] at hh
  rw [← Complex.real_smul, ← inv_smul_eq_iff₀ (by positivity : (2:ℝ)*π ≠ 0)]
  exact hh.symm

theorem Both.parseval_real (hf : Both f) (hg : Both g) :
    (∫ t, (hat f t * conj (hat g t)).re) = 2*π * ∫ x, f x * g x := by
  rw [show (∫ t, (hat f t * conj (hat g t)).re) =
    (∫ t, hat f t * conj (hat g t)).re from integral_re (hf.hat_product hg),
    hf.parseval hg, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem Both.plancherel (hf : Both f) :
    (∫ t, ‖hat f t‖^2) = 2*π * ∫ x, f x^2 := by
  simpa only [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm, ← sq] using hf.parseval_real hf

theorem hat_reflect (f : ℝ → ℝ) (x t : ℝ) :
    hat (fun y ↦ f (x-y)) t = wave t x * conj (hat f t) := by
  rw [← hat_neg, hat, hat]
  conv_lhs => rw [← integral_sub_left_eq_self _ volume x]
  rw [← integral_const_mul]
  simp only [sub_sub_cancel]
  simp only [sub_eq_add_neg, wave_add, wave_flip, mul_assoc]

theorem Both.hat_convolution (hf : Both f) (hg : Both g) (x : ℝ) :
    (∫ t, wave (-t) x * (hat f t * hat g t)) =
      ((2*π : ℝ) : ℂ) * (∫ y, f y * g (x-y) : ℝ) := by
  rw [← hf.parseval (hg.reflect x)]
  simp only [hat_reflect, map_mul, wave_conj, starRingEnd_self_apply]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

end MathPapers.FiniteBandFourierOptimization
