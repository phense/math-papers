-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.FiniteModes. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Contacts.RolleCount
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Derivative bounds for spectra of bounded support
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {ν : Measure ℝ} {w : ℝ → ℂ} {B : ℝ}

def component (w : ℝ → ℂ) (n : ℕ) (x t : ℝ) :=
  (w t * ((t:ℂ)*Complex.I)^n * wave t x).re

def integralMode (ν : Measure ℝ) (w : ℝ → ℂ) (n : ℕ) (x : ℝ) :=
  ∫ t, component w n x t ∂ν

theorem wave_derivative (t x : ℝ) : HasDerivAt (wave t) ((t:ℂ)*Complex.I*wave t x) x := by
  unfold wave
  convert (((hasDerivAt_id' x).ofReal_comp.const_mul (t:ℂ)).mul_const Complex.I).cexp using 1
  simp [mul_comm]

theorem component_derivative (w : ℝ → ℂ) (n : ℕ) (x t : ℝ) :
    HasDerivAt (fun y ↦ component w n y t) (component w (n+1) x t) x := by
  have he := (wave_derivative t x).const_mul (w t * ((t:ℂ)*Complex.I)^n)
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x he
  rw [component,pow_succ,mul_assoc (w t),mul_assoc]
  simpa only [component,mul_assoc] using! hh

theorem component_bound (hw : ∀ t, ‖w t‖ ≤ 1) (n : ℕ) (x t : ℝ) (ht : t ∈ Icc 0 B) :
    ‖component w n x t‖ ≤ B^n := by
  rw [component,Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [norm_mul,norm_pow,wave_norm,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ht.1,mul_one]
  exact (mul_le_of_le_one_left (pow_nonneg ht.1 n) (hw t)).trans
    (pow_le_pow_left₀ ht.1 ht.2 n)

variable [IsFiniteMeasure ν]

theorem component_integral (hv : ∀ᵐ t ∂ν, t ∈ Icc (0:ℝ) B) (hm : Measurable w)
    (hw : ∀ t, ‖w t‖ ≤ 1) (n : ℕ) (x : ℝ) :
    Integrable (component w n x) ν ∧
    ‖integralMode ν w n x‖ ≤ ν.real univ * B^n := by
  have he := hv.mono fun t ht ↦ component_bound hw n x t ht
  have hi : Integrable (component w n x) ν :=
    (integrable_const (B^n)).mono' (by unfold component wave;fun_prop) he
  refine ⟨hi,(norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hi.norm (integrable_const _) he).trans_eq ?_)⟩
  rw [integral_const,smul_eq_mul]

theorem mode_derivative (hv : ∀ᵐ t ∂ν, t ∈ Icc (0:ℝ) B) (hm : Measurable w)
    (hw : ∀ t, ‖w t‖ ≤ 1) (n : ℕ) (x : ℝ) :
    HasDerivAt (integralMode ν w n) (integralMode ν w (n+1) x) x := by
  have hl (k : ℕ) (z : ℝ) := (component_integral hv hm hw k z).1
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=component w n) (F':=component w (n+1)) (univ_mem (f:=𝓝 x))
    (.of_forall fun z ↦ (hl n z).aestronglyMeasurable) (hl n x)
    (hl (n+1) x).aestronglyMeasurable ?_ (integrable_const (B^(n+1))) ?_).2
  · exact hv.mono fun t ht z _ ↦ component_bound hw _ z t ht
  exact ae_of_all _ fun t z _ ↦ component_derivative w n z t

end Cutoff

end MathPapers.FiniteBandFourierOptimization
