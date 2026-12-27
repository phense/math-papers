-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch (Cost, CompactScreen, ScreenAverage, FiniteStability, ScreenLoss, CutoffMinimum, CutoffPrice). See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Cost

/-!
# The finite-band cost, admissible laws and minimizers
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

theorem measurable_kernel (μ : Measure ℝ) [IsFiniteMeasure μ] : Measurable (kernel μ) :=
  (continuous_charFun.measurable.norm.sub (Measurable.ite
    (measurableSet_le measurable_id measurable_const) measurable_const measurable_const)).div
      measurable_id

namespace Plane

variable {μ ν : Measure ℝ} {a s T : ℝ}

def shortCost (μ : Measure ℝ) (T : ℝ) := ∫ t in Ioc 0 T, kernel μ t

theorem finite_segment (hm : LawAt μ a) (T : ℝ) :
    IntegrableOn (kernel μ) (Ioc 0 T) := by
  have := hm.1
  refine (integrableOn_const (C:=max a 1) (s:=Ioc 0 T) (μ:=volume)
    (by rw [Real.volume_Ioc];finiteness)).mono' (measurable_kernel μ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [kernel,Real.norm_eq_abs,abs_div,abs_of_pos ht.1]
  split_ifs with h
  · apply le_max_of_le_left
    rw [div_le_iff₀ ht.1]
    have hc := (abs_norm_sub_norm_le (charFun μ t) 1).trans (hm.chord t)
    simpa [abs_of_pos ht.1,mul_comm] using hc
  apply le_max_of_le_right
  rw [sub_zero,abs_of_nonneg (norm_nonneg _),div_le_one ht.1]
  exact (norm_charFun_le_one t).trans (le_of_not_ge h)

def cut (ν : Measure ℝ) (T : ℝ) := (Iic T).indicator (kernel ν)

theorem cut_int (hn : LawAt ν a) (T : ℝ) :
    IntegrableOn (cut ν T) (Ioi 0) ∧ (∫ t in Ioi 0, cut ν T t) = shortCost ν T := by
  have he : EqOn (cut ν T) ((Ioc 0 T).indicator (kernel ν)) (Ioi 0) := by
    intro t ht
    simp [cut,indicator,mem_Ioi.mp ht]
  refine ⟨(integrableOn_congr_fun he measurableSet_Ioi).mpr
    ((finite_segment hn T).integrable_indicator measurableSet_Ioc).integrableOn,?_⟩
  rw [cut,setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,shortCost]

theorem split_cost (h : FiniteCost μ) (hT : 1 ≤ T) :
    IntegrableOn (fun t ↦ ‖charFun μ t‖/t) (Ioi T) ∧
    J μ-shortCost μ T = ∫ t in Ioi T, ‖charFun μ t‖/t := by
  have ht := zero_le_one.trans hT
  have hi := h.mono_set (Ioi_subset_Ioi ht)
  have he : EqOn (kernel μ) (fun t ↦ ‖charFun μ t‖/t) (Ioi T) := by
    intro t h'
    simp [kernel,(hT.trans_lt (mem_Ioi.mp h')).not_ge]
  refine ⟨hi.congr_fun he measurableSet_Ioi,?_⟩
  rw [J,← Ioc_union_Ioi_eq_Ioi ht,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (h.mono_set Ioc_subset_Ioi_self) hi,shortCost,add_sub_cancel_left,
    setIntegral_congr_fun measurableSet_Ioi he]

theorem short_upper (h : FiniteCost μ) (hT : 1 ≤ T) : shortCost μ T ≤ J μ := by
  rw [← sub_nonneg,(split_cost h hT).2]
  exact setIntegral_nonneg measurableSet_Ioi fun _ hx ↦
    div_nonneg (norm_nonneg _) ((zero_le_one.trans hT).trans (mem_Ioi.mp hx).le)

end Plane

namespace Cutoff

open Plane

variable {a : ℝ}

/-- The fixed-band objective is minimized over all probability measures of the given mean. -/
structure Solves (ν : Measure ℝ) (a T : ℝ) : Prop where
  law : LawAt ν a
  least : ∀ {μ : Measure ℝ}, LawAt μ a → shortCost ν T ≤ shortCost μ T

theorem point_law (ha : 0 ≤ a) : LawAt (Measure.dirac a) a := by
  refine ⟨inferInstance,?_,integrable_dirac (by simp),?_⟩ <;> simp [ha]

end Cutoff

end MathPapers.FiniteBandFourierOptimization
