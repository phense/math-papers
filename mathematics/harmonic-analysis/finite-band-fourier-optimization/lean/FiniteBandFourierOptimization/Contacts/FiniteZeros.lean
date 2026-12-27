-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.FiniteZeros. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Contacts.FiniteModes

/-!
# The supporting phase is unambiguous outside finitely many frequencies
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {ν : Measure ℝ} {T B L : ℝ}

theorem reflected_real [IsProbabilityMeasure ν] (T x : ℝ) :
    integralMode ν (wave (-T)) 0 x = (charFun ν (T-x)).re := by
  have hi : Integrable (wave (T-x)) ν :=
    (integrable_const (1:ℝ)).mono' (by unfold wave;fun_prop) (ae_of_all _ fun z ↦ by simp)
  have he (t : ℝ) : component (wave (-T)) 0 x t = (wave (T-x) t).re := by
    have hh : wave (-T) t * wave t x = conj (wave (T-x) t) := by
      rw [wave_conj]
      unfold wave
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [component,pow_zero,mul_one,hh,Complex.conj_re]
  simp only [integralMode,he,charFun_apply_real]
  exact integral_re hi

theorem finite_zeros [IsProbabilityMeasure ν] (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hv : ∀ᵐ t ∂ν, t ∈ Icc (0:ℝ) B) :
    {t | t ∈ Icc (0:ℝ) T ∧ (charFun ν t).re = 0}.Finite := by
  have hm : Measurable (wave (-T)) := by unfold wave;fun_prop
  have hw (t : ℝ) : ‖wave (-T) t‖ ≤ 1 := (wave_norm _ _).le
  have he : 1 ≤ integralMode ν (wave (-T)) 0 T := by simp [reflected_real]
  have hi := zeros_finite (mode_derivative hv hm hw) hT hB he (fun n _ x _ ↦ by
    have hl := (component_integral hv hm hw n x).2
    rw [probReal_univ,one_mul] at hl
    exact (le_abs_self _).trans hl)
  refine (hi.image (T-·)).subset ?_
  rintro t ⟨ht,hz⟩
  refine ⟨T-t,⟨⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩,?_⟩,sub_sub_cancel T t⟩
  rwa [reflected_real,sub_sub_cancel]

theorem Priced.ae_nonzero (hn : Priced ν T L) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), charFun ν t ≠ 0 := by
  have := hn.law.1
  have ht := hn.positive
  have hb : 0 ≤ outerRadius T := by unfold outerRadius;positivity
  have hf := finite_zeros ht.le hb hn.compact
  have he := measure_eq_zero_iff_ae_notMem.mp (hf.measure_zero volume)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae he] with t ht he'
  exact fun h0 ↦ he' ⟨Ioc_subset_Icc_self ht,by rw [h0,Complex.zero_re]⟩

end Cutoff

end MathPapers.FiniteBandFourierOptimization
