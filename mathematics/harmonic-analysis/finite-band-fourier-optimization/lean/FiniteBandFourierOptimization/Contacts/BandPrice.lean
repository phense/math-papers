-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.BandPrice. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Contacts.InitialAtom

/-!
# The exact finite-band price is determined by the endpoint frequency
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {ν μ : Measure ℝ} {a s T L : ℝ}

def lossFromPoint (ν : Measure ℝ) (t : ℝ) := (‖charFun ν t‖-1)/t

theorem point_difference (hn : LawAt ν a) (T : ℝ) :
    IntegrableOn (lossFromPoint ν) (Ioc 0 T) ∧ (∫ t in Ioc 0 T, lossFromPoint ν t) =
      shortCost ν T - shortCost (Measure.dirac 0) T := by
  have he : lossFromPoint ν = kernel ν - kernel (Measure.dirac 0) := by
    funext t
    rw [Pi.sub_apply,kernel,kernel,charFun_dirac]
    simp [lossFromPoint,← sub_div]
  have hi := finite_segment hn T
  have hj := finite_segment (point_law (a:=0) le_rfl) T
  rw [he,integral_sub' hi hj]
  exact ⟨hi.sub hj,rfl⟩

theorem point_scale (hn : LawAt ν a) (ht : 0 < T) (hs : 0 < s) :
    (∫ t in (0:ℝ)..s*T, lossFromPoint ν t) =
      shortCost (dilate s ν) T - shortCost (Measure.dirac 0) T := by
  have he := scale_difference hn (point_law (a:=0) le_rfl) hs (s*T)
  have hz : dilate s (Measure.dirac 0) = Measure.dirac 0 := by
    simp [dilate]
  rw [intervalIntegral.integral_of_le (mul_pos hs ht).le,(point_difference hn _).2,← he,
    mul_div_cancel_left₀ _ hs.ne',hz]

theorem Priced.balance (hn : Priced ν T L) : L = 1 - ‖charFun ν T‖ := by
  have hm := hn.law
  have ht := hn.positive
  have := hm.1
  let f (s : ℝ) := (∫ t in (0:ℝ)..s*T, lossFromPoint ν t) + L*s
  have hmin : IsLocalMin f 1 := by
    filter_upwards [lt_mem_nhds one_pos] with s hs
    have hu := hn.global (hm.dilate hs)
    change f 1 ≤ f s
    unfold f
    rw [one_mul,intervalIntegral.integral_of_le ht.le,(point_difference hm T).2,point_scale hm ht hs]
    linarith only [hu]
  have hc : ContinuousAt (lossFromPoint ν) T :=
    (continuous_charFun.norm.continuousAt.sub continuousAt_const).div continuousAt_id ht.ne'
  have hj : Measurable (lossFromPoint ν) := by unfold lossFromPoint;fun_prop
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr (point_difference hm T).1
  have hd : HasDerivAt (fun z ↦ ∫ t in (0:ℝ)..z, lossFromPoint ν t)
      (lossFromPoint ν T) (1*T) := by
    rw [one_mul]
    exact intervalIntegral.integral_hasDerivAt_right hi
      hj.stronglyMeasurable.stronglyMeasurableAtFilter hc
  have hl : HasDerivAt f (lossFromPoint ν T*(1*T)+L*1) 1 :=
    (hd.comp 1 (h := fun y : ℝ ↦ y*T)
      (h₂ := fun z ↦ ∫ t in (0:ℝ)..z, lossFromPoint ν t)
      ((hasDerivAt_id' (1:ℝ)).mul_const T)).add ((hasDerivAt_id' (1:ℝ)).const_mul L)
  have hz := hmin.hasDerivAt_eq_zero hl
  rw [one_mul,mul_one,lossFromPoint,div_mul_cancel₀ _ ht.ne'] at hz
  linarith

theorem Priced.endpoint (hn : Priced ν T L) (hm : Solves μ 1 T) :
    L = 1 - ‖charFun μ T‖ := by
  have h : Priced μ T L :=
    ⟨hn.positive,hm.law,fun hη ↦ (hm.least hn.law).trans (hn.global hη)⟩
  exact h.balance

theorem price_interval (hn : Solves ν 1 T) (ht : 0 < T) :
    min 1 T/21 ≤ 1 - ‖charFun ν T‖ ∧ 1 - ‖charFun ν T‖ ≤ min 1 T := by
  obtain ⟨L,hl⟩ := hn.priced ht
  have he := (abs_norm_sub_norm_le (charFun ν T) 1).trans (hn.law.chord T)
  rw [norm_one,abs_of_pos ht,mul_one] at he
  exact ⟨hl.floor.trans_eq hl.balance,le_min (sub_le_self _ (norm_nonneg _))
    (by linarith only [(abs_le.mp he).1])⟩

end Cutoff

end MathPapers.FiniteBandFourierOptimization
