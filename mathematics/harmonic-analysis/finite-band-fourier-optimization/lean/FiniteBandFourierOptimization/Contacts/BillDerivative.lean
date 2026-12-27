-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.BillDerivative. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Contacts.FiniteContact

/-!
# Derivatives of the compact dual function on the real line
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {ν : Measure ℝ} {a L T t : ℝ} {q : ℝ → ℂ}

def turned (q : ℝ → ℂ) (t : ℝ) := q t * Complex.I

def gradient (q : ℝ → ℂ) (T : ℝ) :=
  integralMode (volume.restrict (Ioc 0 T)) (turned q) 0

theorem turned_bound (hq : Screen q T L) (t : ℝ) : ‖turned q t‖ ≤ 1 := by
  rw [turned,norm_mul,Complex.norm_I,mul_one]
  exact hq.norm t

theorem turned_measurable (hq : Screen q T L) : Measurable (turned q) :=
  hq.measurable.mul measurable_const

theorem line_derivative (q : ℝ → ℂ) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y ↦ line q y t) (component (turned q) 0 x t) x := by
  have he := (wave_derivative t x).const_mul (q t)
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x he
  have h : q t * ((t:ℂ)*Complex.I*wave t x) = (t:ℂ)*(turned q t*wave t x) := by
    unfold turned;ring
  have hd : HasDerivAt (fun y ↦ (q t * wave t y).re)
      (q t * ((t:ℂ)*Complex.I*wave t x)).re x := hh
  rw [h,Complex.re_ofReal_mul] at hd
  simpa only [line,evaluation,component,pow_zero,mul_one,mul_div_cancel_left₀ _ ht.ne'] using
    (hd.sub_const (if t ≤ 1 then 1 else 0)).div_const t

theorem field_derivative (hq : Screen q T L) (x : ℝ) :
    HasDerivAt (shortBill q T) (gradient q T x) x := by
  have hi : IsFiniteMeasure (volume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc];finiteness⟩
  have hv : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ Icc 0 T :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ Ioc_subset_Icc_self ht
  have hj := (component_integral hv (turned_measurable hq) (turned_bound hq) 0 x).1
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=line q) (F':=component (turned q) 0) (univ_mem (f:=𝓝 x))
    (.of_forall fun z ↦ (hq.line_segment z).aestronglyMeasurable) (hq.line_segment x)
    hj.aestronglyMeasurable ?_ (integrable_const (T^0)) ?_).2
  · exact hv.mono fun t ht z _ ↦ component_bound (turned_bound hq) _ z t ht
  exact (ae_restrict_mem measurableSet_Ioc).mono fun _ ht z _ ↦ line_derivative q ht.1 z

theorem gradient_bound (hq : Screen q T L) (ht : 0 < T) (x : ℝ) :
    |gradient q T x| ≤ T := by
  have hi : IsFiniteMeasure (volume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc];finiteness⟩
  have hv : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ Icc 0 T :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ Ioc_subset_Icc_self ht
  have h := (component_integral hv (turned_measurable hq) (turned_bound hq) 0 x).2
  rw [Real.norm_eq_abs,Measure.real_def,Measure.restrict_apply_univ,← Measure.real_def,
    volume_real_Ioc,sub_zero,max_eq_left ht.le,pow_zero,mul_one] at h
  exact h

end Cutoff

end MathPapers.FiniteBandFourierOptimization
