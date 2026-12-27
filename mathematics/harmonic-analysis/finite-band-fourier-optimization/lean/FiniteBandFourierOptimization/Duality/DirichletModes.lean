-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.DirichletModes. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Duality.ModeKernel

/-!
# The first Dirichlet mode and its derivative for a contractive cutoff
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Plane

def clip (f : ℝ → ℝ) := (Ioo (0:ℝ) 1).indicator f

theorem clip_both {f : ℝ → ℝ} (hf : Continuous f) : Both (clip f) := by
  have hh : Integrable (clip f) :=
    ((hf.integrableOn_Icc (a:=0) (b:=1)).mono_set Ioo_subset_Icc_self).integrable_indicator
      measurableSet_Ioo
  refine ⟨hh,(memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mpr ?_⟩
  have h : (fun x ↦ clip f x^2) = clip (fun x ↦ f x^2) := by
    funext x;by_cases hx : x ∈ Ioo (0:ℝ) 1 <;> simp [clip,hx]
  rw [h]
  exact (((hf.pow 2).integrableOn_Icc (a:=0) (b:=1)).mono_set
    Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo

theorem clip_square (f : ℝ → ℝ) :
    (∫ x, clip f x^2) = ∫ x in (0:ℝ)..1, f x^2 := by
  have h (x : ℝ) : clip f x^2 = clip (fun x ↦ f x^2) x := by
    by_cases hx : x ∈ Ioo (0:ℝ) 1 <;> simp [clip,hx]
  simp only [h]
  rw [clip,integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one]

theorem clip_hat (f : ℝ → ℝ) (t : ℝ) :
    hat (clip f) t = ∫ x in (0:ℝ)..1, wave t x*f x := by
  have hh (x : ℝ) : wave t x*(clip f x:ℂ) =
      (Ioo (0:ℝ) 1).indicator (fun z ↦ wave t z * f z) x := by
    by_cases hx : x ∈ Ioo (0:ℝ) 1 <;> simp [clip,hx]
  simp only [hat,hh,integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one]

def ground := clip fun x ↦ sin (π*x)
def partner := clip fun x ↦ cos (π*x)

theorem dirichlet_modes : Modes ground partner π := by
  refine ⟨pi_pos,clip_both (by fun_prop),clip_both (by fun_prop),?_,?_,
    fun _ hx ↦ by simp [ground,clip,hx],fun _ hx ↦ by simp [partner,clip,hx],?_⟩
  · rw [ground,clip_square,intervalIntegral.integral_comp_mul_left (fun x ↦ sin x^2) pi_ne_zero,
      mul_zero,mul_one,integral_sin_sq]
    simp only [sin_pi,sin_zero,zero_mul,sub_zero,zero_add,smul_eq_mul]
    field_simp
  · rw [partner,clip_square,intervalIntegral.integral_comp_mul_left (fun x ↦ cos x^2) pi_ne_zero,
      mul_zero,mul_one,integral_cos_sq]
    simp only [sin_pi,sin_zero,mul_zero,sub_zero,zero_add,smul_eq_mul]
    field_simp
  intro t
  have hu (x : ℝ) : HasDerivAt (wave t) ((t:ℂ)*Complex.I*wave t x) x := by
    unfold wave
    convert (((hasDerivAt_id' x).ofReal_comp.const_mul (t:ℂ)).mul_const Complex.I).cexp using 1
    simp [mul_comm]
  have hv (x : ℝ) : HasDerivAt (fun z ↦ (sin (π*z):ℂ)) ((π:ℂ)*cos (π*x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id' x).const_mul π).sin.ofReal_comp
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a:=0) (b:=1) (u:=wave t) (u':=fun x ↦ (t:ℂ)*Complex.I*wave t x)
    (v:=fun x ↦ (sin (π*x):ℂ)) (v':=fun x ↦ (π:ℂ)*cos (π*x))
    (fun x _ ↦ hu x) (fun x _ ↦ hv x)
    (Continuous.intervalIntegrable (by unfold wave;fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [mul_zero,mul_one,sin_zero,sin_pi,Complex.ofReal_zero,sub_zero,zero_sub,
    mul_left_comm (wave _ _) (π:ℂ),mul_assoc ((t:ℂ)*Complex.I),
    intervalIntegral.integral_const_mul] at hh
  rw [partner,ground,clip_hat,clip_hat,hh,neg_mul]

end Plane

end MathPapers.FiniteBandFourierOptimization
