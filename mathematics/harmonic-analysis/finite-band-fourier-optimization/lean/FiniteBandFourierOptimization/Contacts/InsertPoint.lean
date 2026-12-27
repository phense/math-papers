-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.InsertPoint. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Contacts.PolarScreen

/-!
# Optimality against point masses by taking the limit of norming phases
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {ν : Measure ℝ} {w x t T L : ℝ}

def insertPoint (ν : Measure ℝ) (x w : ℝ) := LogEnergy.blend (Measure.dirac x) ν w

theorem inserted_law (hn : LawAt ν 1) (hx : 0 ≤ x) (hw : w ∈ Icc (0:ℝ) 1) :
    LawAt (insertPoint ν x w) (w*x+(1-w)*1) := LogEnergy.weighted_law (point_law hx) hn hw

theorem insert_screen (hn : Priced ν T L) (hx : 0 ≤ x) (hw : w ∈ Icc (0:ℝ) 1) :
    Screen (polar (insertPoint ν x w) T) T (2*(x+1)+1/T) := by
  refine polar_screen (inserted_law hn.law hx hw) hn.positive ?_
  linarith only [mul_le_of_le_one_left hx hw.2,hw.1]

theorem Priced.insert (hn : Priced ν T L) (hx : 0 ≤ x) (hw : 0 < w) (hu : w ≤ 1) :
    shortCost ν T ≤ shortBill (polar (insertPoint ν x w) T) T x + L*(x-1) := by
  have hw1 : w ∈ Icc (0:ℝ) 1 := ⟨hw.le,hu⟩
  have hs := insert_screen hn hx hw1
  have hi := inserted_law hn.law hx hw1
  have he := hn.global hi
  obtain ⟨hf,hb⟩ := Screen.band_weak hs hn.law
  have hh := (Screen.band_weak hs (point_law hx)).1
  erw [← field_exact hi hn.positive,
    LogEnergy.blend_integral hw1 hh hf,integral_dirac,smul_eq_mul,smul_eq_mul] at he
  apply le_of_mul_le_mul_left _ hw
  linarith only [he,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hu)]

theorem positive_weights : ∀ᶠ w : ℝ in 𝓝[>] 0, w ∈ Ioc (0:ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with w hw hu using ⟨hw,le_of_lt hu⟩

theorem insert_phase_limit [IsProbabilityMeasure ν] (x : ℝ) (ht : t ≤ T)
    (hz : charFun ν t ≠ 0) :
    Tendsto (fun w : ℝ ↦ polar (insertPoint ν x w) T t) (𝓝[>] 0) (𝓝 (polar ν T t)) := by
  have he : Tendsto (fun w : ℝ ↦ charFun (insertPoint ν x w) t) (𝓝[>] 0)
      (𝓝 (charFun ν t)) := by
    let f (w : ℝ) := w • charFun (Measure.dirac x) t + (1-w) • charFun ν t
    have hc : Continuous f := by unfold f;fun_prop
    have hh : Tendsto f (𝓝[>] 0) (𝓝 (charFun ν t)) := by
      simpa only [show f 0 = charFun ν t by simp [f]] using
        (hc.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
    apply hh.congr'
    filter_upwards [positive_weights] with w hw
    exact (LogEnergy.blend_char (μ:=Measure.dirac x) (ν:=ν) ⟨hw.1.le,hw.2⟩ t).symm
  have hh := continuousAt_phase (z:=1-charFun ν t) (by simpa)
  simp only [on_band _ ht]
  exact ((hh.tendsto.comp (he.const_sub 1))).star

theorem Priced.field_limit (hn : Priced ν T L) (hx : 0 ≤ x) :
    Tendsto (fun w : ℝ ↦ shortBill (polar (insertPoint ν x w) T) T x) (𝓝[>] 0)
      (𝓝 (shortBill (polar ν T) T x)) := by
  have := hn.law.1
  have hi : IntegrableOn (fun _ ↦ |x|+(2*(x+1)+1/T)+1) (Ioc 0 T) :=
    integrableOn_const (by rw [Real.volume_Ioc];finiteness)
  unfold shortBill
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · filter_upwards [positive_weights] with w hw
    exact (Screen.line_segment (insert_screen hn hx ⟨hw.1.le,hw.2⟩) x).aestronglyMeasurable
  · filter_upwards [positive_weights] with w hw
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (insert_screen hn hx ⟨hw.1.le,hw.2⟩).line_bound x ht.1
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hn.ae_nonzero] with t ht hz
  have hu := (insert_phase_limit x ht.2 hz).mul_const (wave t x)
  exact ((Complex.continuous_re.continuousAt.tendsto.comp hu).sub_const _).div_const _

theorem Priced.minorant (hn : Priced ν T L) (hx : 0 ≤ x) :
    shortCost ν T ≤ shortBill (polar ν T) T x + L*(x-1) := by
  apply ge_of_tendsto ((hn.field_limit hx).add_const (L*(x-1)))
  filter_upwards [positive_weights] with w hw using hn.insert hx hw.1 hw.2

end Cutoff

end MathPapers.FiniteBandFourierOptimization
