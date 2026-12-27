-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.TailCutoff. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Contacts.TailReturn

/-!
# A preliminary support bound for any fixed-band minimizer
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {ν : Measure ℝ} {a B h T L : ℝ}

theorem split_bill {f : ℝ → ℝ} {M N : ℝ} (hf : IntegrableOn f (Ioc 0 T))
    (hh : 0 ≤ h) (he : h ≤ T) (hl : ∀ t ∈ Ioc 0 h, f t ≤ M)
    (hu : ∀ t ∈ Ioc h T, f t ≤ N) :
    (∫ t in Ioc 0 T, f t) ≤ h*M+(T-h)*N := by
  have hi := hf.mono_set (Ioc_subset_Ioc_right he)
  have hj := hf.mono_set (Ioc_subset_Ioc_left hh)
  have hx := setIntegral_mono_on hi (integrableOn_const (C:=M) (s:=Ioc 0 h) (μ:=volume)
    (by rw [Real.volume_Ioc];finiteness)) measurableSet_Ioc hl
  have hy := setIntegral_mono_on hj (integrableOn_const (C:=N) (s:=Ioc h T) (μ:=volume)
    (by rw [Real.volume_Ioc];finiteness)) measurableSet_Ioc hu
  rw [← Ioc_union_Ioc_eq_Ioc hh he,setIntegral_union
    (show Disjoint (Ioc 0 h) (Ioc h T) from disjoint_left.mpr fun _ hx hy ↦ hy.1.not_ge hx.2)
    measurableSet_Ioc hi hj]
  simpa only [setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left hh,
    max_eq_left (sub_nonneg.mpr he),smul_eq_mul] using add_le_add hx hy

theorem trimmed_cost (hn : LawAt ν a) (hh : 0 < h) (ht : h ≤ T)
    (hB : B = 2*T/h^2) :
    shortCost (ν.map (trimmed B)) T - shortCost ν T ≤ 2*h*(∫ x, discard B x ∂ν) := by
  have hT := hh.trans_le ht
  have hp : 0 < B := by rw [hB];positivity
  have he := finite_segment (trimmed_law hn B) T
  have hi := finite_segment hn T
  have hl : 0 ≤ ∫ x, discard B x ∂ν := integral_nonneg (discard_nonneg hp.le)
  rw [shortCost,shortCost,← integral_sub' he hi]
  have hc : ∀ t ∈ Ioc h T, 2 ≤ t*(h/T)*B := by
    intro t h'
    have h0 := mul_le_mul_of_nonneg_right h'.1.le (show 0 ≤ h/T*B by positivity)
    rw [← mul_assoc,← mul_assoc,show h*(h/T)*B = 2 by rw [hB];field_simp] at h0
    exact h0
  refine (split_bill (he.sub hi) hh.le ht (fun _ hx ↦ trimmed_bill hn hp hx.1 zero_le_one
    (.inl le_rfl)) (fun t hx ↦ trimmed_bill hn hp (hh.trans hx.1)
    (div_pos hh hT).le (.inr (hc t hx)))).trans ?_
  have hd : (T-h)*(h/T) ≤ h := by
    rw [← mul_div_assoc,div_le_iff₀ hT]
    nlinarith
  linarith only [mul_le_mul_of_nonneg_right hd hl]

def outerRadius (T : ℝ) := 2*T/(min 1 T / 160)^2

theorem Priced.compact (hn : Priced ν T L) :
    ∀ᵐ x ∂ν, x ∈ Icc (0:ℝ) (outerRadius T) := by
  have ht := hn.positive
  let h := min 1 T / 160
  have hh : 0 < h := by unfold h;positivity
  have hT : h ≤ T := by unfold h;linarith [min_le_right (1:ℝ) T]
  let B := outerRadius T
  have hp : 0 < B := by unfold B outerRadius;positivity
  have hl : 2*h < L := by unfold h;linarith only [hn.floor,lt_min one_pos ht]
  have hu := trimmed_cost (B:=B) hn.law hh hT rfl
  have he := hn.global (trimmed_law hn.law B)
  have hi : 0 ≤ ∫ x, discard B x ∂ν := integral_nonneg (discard_nonneg hp.le)
  have hz : (∫ x, discard B x ∂ν) = 0 := by
    by_contra h
    linarith only [hu,he,mul_lt_mul_of_pos_right hl (hi.lt_of_ne (Ne.symm h))]
  have hf := (integral_eq_zero_iff_of_nonneg (discard_nonneg hp.le)
    (discard_integrable hn.law B)).mp hz
  filter_upwards [hn.law.2.1,hf] with x hx hx'
  refine ⟨hx,?_⟩
  by_contra! h
  change B < x at h
  rw [discard,indicator_of_mem (mem_Ioi.mpr h),id_eq,Pi.zero_apply] at hx'
  exact (hp.trans h).ne' hx'

end Cutoff

end MathPapers.FiniteBandFourierOptimization
