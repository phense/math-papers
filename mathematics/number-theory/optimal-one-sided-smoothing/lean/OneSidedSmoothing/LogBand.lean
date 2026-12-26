module

public import OneSidedSmoothing.Cost
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two exact integrals at the moving frequency threshold
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {h : ℝ}

theorem log_at_zero (_hh : 0 < h) :
    IntegrableOn log (Ioc 0 h) := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := h)).1

theorem log_band (hh : 0 < h) :
    IntegrableOn (fun t ↦ log h - log t) (Ioc 0 h) ∧
      (∫ t in Ioc 0 h, log h - log t) = h := by
  have hc : IntegrableOn (fun _ ↦ log h) (Ioc (0 : ℝ) h) :=
    integrableOn_const (by rw [Real.volume_Ioc];finiteness)
  refine ⟨hc.sub (log_at_zero hh),?_⟩
  rw [integral_sub hc (log_at_zero hh),setIntegral_const,
    ← intervalIntegral.integral_of_le hh.le,integral_log_from_zero,Real.volume_real_Ioc,
    sub_zero,max_eq_left hh.le,smul_eq_mul]
  ring

def stepCharge (h t : ℝ) := (Ioc h 1).indicator (fun z ↦ (log z-log h)/z) t

theorem step_integral (hh : 0 < h) (hh' : h ≤ 1) :
    IntegrableOn (stepCharge h) (Ioi h) ∧
    (∫ t in Ioi h, stepCharge h t) = (log h)^2/2 := by
  have hc : ContinuousOn (fun t ↦ (log t-log h)/t) (Icc h 1) := by
    have hn : ∀ t ∈ Icc h 1, t ≠ 0 := fun _ ht ↦ (hh.trans_le ht.1).ne'
    exact ((continuousOn_id.log hn).sub continuousOn_const).div continuousOn_id hn
  have hi : IntegrableOn (fun t ↦ (log t-log h)/t) (Ioc h 1) := hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine ⟨(hi.integrable_indicator measurableSet_Ioc).integrableOn,?_⟩
  change (∫ t in Ioi h, (Ioc h 1).indicator (fun z ↦ (log z-log h)/z) t) = _
  rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le hh']
  let F (t : ℝ) := (log t-log h)^2/2
  have hd (t : ℝ) (ht : t ∈ uIcc h 1) : HasDerivAt F ((log t-log h)/t) t := by
    rw [uIcc_of_le hh'] at ht
    have ht' := hh.trans_le ht.1
    have ha := (((hasDerivAt_log ht'.ne').sub_const (log h)).pow 2).div_const 2
    convert ha using 1
    simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hh' |>.mpr hi)]
  simp [F]

end Prime

end MathPapers.OneSidedSmoothing
