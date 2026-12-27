-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.ContactCount. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Contacts.ContactRadius

/-!
# A common finite contact set of size linear in the bandwidth
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {ν μ : Measure ℝ} {T L : ℝ}

def contactMode (ν : Measure ℝ) (T L : ℝ) : ℕ → ℝ → ℝ
  | 0 => slack ν T L
  | 1 => fun x ↦ gradient (polar ν T) T x + L
  | n+2 => integralMode (volume.restrict (Ioc 0 T)) (turned (polar ν T)) (n+1)

theorem Priced.contact_derivative (hn : Priced ν T L) (n : ℕ) (x : ℝ) :
    HasDerivAt (contactMode ν T L n) (contactMode ν T L (n+1) x) x := by
  have hi : IsFiniteMeasure (volume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc];finiteness⟩
  have hv : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ Icc 0 T :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ Ioc_subset_Icc_self ht
  have hq := polar_screen hn.law hn.positive le_rfl
  have hd := mode_derivative hv (turned_measurable hq) (turned_bound hq)
  match n with
  | 0 => exact hn.slack_derivative _
  | 1 => exact (hd 0 x).add_const L
  | n+2 => exact hd (n+1) x

theorem Priced.contact_growth (hn : Priced ν T L) (n : ℕ) (h : 2 ≤ n) (x : ℝ) :
    contactMode ν T L n x ≤ T^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm,contactMode]
  have hi : IsFiniteMeasure (volume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc];finiteness⟩
  have hv : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ Icc 0 T :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ Ioc_subset_Icc_self ht
  have hq := polar_screen hn.law hn.positive le_rfl
  have hh := (component_integral hv (turned_measurable hq) (turned_bound hq) (k+1) x).2
  rw [Real.norm_eq_abs,Measure.real_def,Measure.restrict_apply_univ,← Measure.real_def,
    volume_real_Ioc,sub_zero,max_eq_left hn.positive.le,mul_comm,← pow_succ] at hh
  exact (le_abs_self _).trans hh

theorem reach_product (ht : 0 < T) : T*reach T = 512*max 1 T := by
  rw [reach]
  rcases le_total T 1 with h|h
  · rw [min_eq_right h,max_eq_left h,mul_div_cancel₀ _ ht.ne',mul_one]
  rw [min_eq_left h,max_eq_right h,div_one,mul_comm]

theorem Priced.finite_contacts (hn : Priced ν T L) :
    ∃ S : Finset ℝ, (S.card:ℝ) ≤ 1 + 696*max 1 T ∧
      (∀ x, x ∈ S ↔ 0 ≤ x ∧ slack ν T L x = 0) ∧
      (∀ x ∈ S, x < reach T) ∧
      ∀ {μ : Measure ℝ}, Solves μ 1 T → ∀ᵐ x ∂μ, x ∈ S := by
  have ht := hn.positive
  have hx := (reach_pos ht).le
  have he : 1 ≤ contactMode ν T L 0 (reach T) := hn.wall le_rfl
  have hu := zeros_finite hn.contact_derivative hx ht.le he
    (fun n h x _ ↦ hn.contact_growth n h x)
  let S := hu.toFinset
  have hs : ∀ x, x ∈ S ↔ x ∈ Icc 0 (reach T) ∧ slack ν T L x = 0 := by
    intro x
    exact hu.mem_toFinset
  have hz : 0 ∈ S := (hs 0).mpr ⟨left_mem_Icc.mpr hx,hn.origin⟩
  have hc := stationary_count hn.contact_derivative hx ht.le he
    (fun n h x _ ↦ hn.contact_growth n h x) hz (fun x h ↦ (hs x).mp h)
    (fun x h hp ↦ hn.stationary hp ((hs x).mp h).2)
  rw [reach_product ht] at hc
  have hb : exp 1 ≤ 696/256 := by linarith only [exp_one_lt_d9]
  have hv := mul_le_mul_of_nonneg_right hb (show 0 ≤ max 1 T by positivity)
  have hl (x : ℝ) (h : slack ν T L x = 0) : x < reach T :=
    lt_of_not_ge fun h' ↦ one_pos.not_ge ((hn.wall h').trans_eq h)
  have he' : ∀ x, x ∈ S ↔ 0 ≤ x ∧ slack ν T L x = 0 := by
    intro x
    rw [hs]
    exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,(hl x h.2).le⟩,h.2⟩⟩
  refine ⟨S,by linarith only [hv,hc],he',fun x h ↦ hl x ((he' x).mp h).2,?_⟩
  intro μ hm
  filter_upwards [hm.law.2.1,((hn.optimal_iff hm.law).mp hm).1] with x hx hx'
  exact (he' x).mpr ⟨hx,hx'⟩

end Cutoff

end MathPapers.FiniteBandFourierOptimization
