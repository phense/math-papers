-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.BandLimits. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Terminal.TerminalControl

/-!
# Uniform bounds and both endpoints of the relative optimum
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {T : ℝ}

theorem point_one : shortCost (Measure.dirac 0) 1 = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  simp [kernel,hx.2,charFun_dirac]

theorem relative_bounds (ht : 0 < T) :
    fullValue-log (T+2*π) ≤ relativeValue T ∧ relativeValue T ≤ fullValue-log T := by
  obtain ⟨ν,hν⟩ := exists_solution ht 1
  have he := hν.relative_mean ht
  rw [mul_one,point_one,sub_zero] at he
  rw [he]
  have hl := short_lower hν.law ht.le le_rfl
  rw [div_one] at hl
  obtain ⟨p,hp⟩ := exists_best
  obtain ⟨hm,hf,hj⟩ := hp.1.optimizer_law ht
  rw [← hp.value_eq] at hj
  exact ⟨hl,((hν.least hm).trans (short_upper hf le_rfl)).trans_eq hj⟩

theorem relative_error (ht : 0 < T) :
    0 ≤ fullValue-(relativeValue T+log T) ∧
      fullValue-(relativeValue T+log T) ≤ 2*π/T := by
  obtain ⟨hl,hu⟩ := relative_bounds ht
  have h := log_le_sub_one_of_pos (show 0 < (T+2*π)/T by positivity)
  rw [log_div (by positivity) ht.ne',add_div,div_self ht.ne'] at h
  constructor <;> linarith

theorem adjusted_limit :
    Tendsto (fun t ↦ relativeValue t + log t) atTop (𝓝 fullValue) := by
  have hh : Tendsto (fun t ↦ fullValue-(relativeValue t+log t)) atTop (𝓝 0) :=
    squeeze_zero' ((eventually_gt_atTop 0).mono fun _ ht ↦ (relative_error ht).1)
      ((eventually_gt_atTop 0).mono fun _ ht ↦ (relative_error ht).2)
      (tendsto_const_nhds.div_atTop tendsto_id)
  simpa only [sub_sub_cancel,sub_zero] using (tendsto_const_nhds (x:=fullValue)).sub hh

theorem relative_zero : relativeValue 0 = 0 := by simp [relativeValue,shortCost]

theorem relative_origin : ContinuousWithinAt relativeValue (Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt,relative_zero]
  apply squeeze_zero_norm' _ (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0)))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h := (selected_solves t).law
  rw [relativeValue,← (point_difference h t).2]
  have hi : IntegrableOn (fun _ ↦ (1:ℝ)) (Ioc 0 t) :=
    integrableOn_const (by rw [Real.volume_Ioc];finiteness)
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hu := (abs_norm_sub_norm_le (charFun (selected t) x) 1).trans (h.chord x)
    rw [norm_one,abs_of_pos hx.1,mul_one] at hu
    rwa [lossFromPoint,Real.norm_eq_abs,abs_div,abs_of_pos hx.1,div_le_one hx.1]
  · simp [Real.volume_real_Ioc,max_eq_left (le_of_lt (mem_Ioi.mp ht))]

end Cutoff

end MathPapers.FiniteBandFourierOptimization
