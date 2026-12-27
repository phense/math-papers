-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch (CompactScreen, PatchScreen). See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Duality.KernelSupport
public import FiniteBandFourierOptimization.Objective

/-!
# Measurable compact dual tests for the compensated Fourier integral
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Plane

def line (q : ℝ → ℂ) (x : ℝ) := evaluation (fun t ↦ q t*wave t x)
def bill (q : ℝ → ℂ) (x : ℝ) := ∫ t in Ioi 0, line q x t
structure Screen (q : ℝ → ℂ) (T L : ℝ) : Prop where
  measurable : Measurable q
  norm : ∀ t, ‖q t‖ ≤ 1
  off : ∀ t, T < t → q t = 0
  near : ∀ t > 0, ‖q t-1‖ ≤ t*L

variable {q : ℝ → ℂ} {T A B L t x : ℝ} {μ : Measure ℝ}

theorem Screen.positive (h : Screen q T L) : 0 ≤ L := by
  simpa only [one_mul] using (norm_nonneg _).trans (h.near 1 one_pos)

theorem Screen.line_bound (h : Screen q T L) (x : ℝ) (ht : 0 < t) :
    ‖line q x t‖ ≤ |x|+L+1 := by
  have hh : ‖wave t x-1‖ ≤ t * |x| := by
    rw [wave,mul_comm _ Complex.I,← Complex.ofReal_mul]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos ht]
  rw [line,evaluation,Real.norm_eq_abs,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  rcases le_or_gt t 1 with hl|hl
  · rw [ite_eq_left hl,← Complex.one_re,← Complex.sub_re,Complex.one_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    have he := dist_triangle (q t*wave t x) (q t) 1
    simp only [dist_eq_norm] at he
    rw [← mul_sub_one,norm_mul] at he
    have hm := mul_le_of_le_one_left (norm_nonneg (wave t x-1)) (h.norm t)
    nlinarith [h.near t ht]
  rw [ite_eq_right hl.not_ge,sub_zero]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,wave_norm,mul_one]
  exact (h.norm t).trans (one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg x,h.positive]) hl.le)

theorem Screen.line_measurable (h : Screen q T L) :
    Measurable (fun z : ℝ × ℝ ↦ line q z.1 z.2) := by
  have hm := h.measurable
  unfold line evaluation wave
  exact (Measurable.sub (by fun_prop)
    (Measurable.ite (measurableSet_le measurable_snd measurable_const)
      measurable_const measurable_const)).div measurable_snd

theorem Screen.bill_on (h : Screen q T L) (hT : 1 ≤ T) (x : ℝ) :
    bill q x = ∫ t in Ioc 0 T, line q x t := by
  let s := Ioc (0:ℝ) T
  have he : EqOn (line q x) (s.indicator (line q x)) (Ioi 0) := by
    intro t ht
    rcases le_or_gt t T with hl|hl
    · exact (indicator_of_mem (show t ∈ s from ⟨ht,hl⟩) _).symm
    rw [indicator_of_notMem (show t ∉ s from fun h' ↦ hl.not_ge h'.2)]
    simp [line,evaluation,h.off t hl,(hT.trans_lt hl).not_ge]
  rw [bill,setIntegral_congr_fun measurableSet_Ioi he,setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (show s ⊆ Ioi 0 from fun _ ht ↦ ht.1)]

theorem Screen.line_segment (h : Screen q T L) (x : ℝ) :
    IntegrableOn (line q x) (Ioc 0 T) := by
  have hm : Measurable (line q x) :=
    h.line_measurable.comp (measurable_const.prodMk measurable_id)
  refine (integrableOn_const (C:=|x|+L+1) (s:=Ioc 0 T) (μ:=volume)
    (by rw [Real.volume_Ioc];finiteness)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using h.line_bound x ht.1

end Plane

end MathPapers.FiniteBandFourierOptimization
