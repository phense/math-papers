-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.CommonGrid. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Contacts.ContactCount

/-!
# Transfer of contact sets, endpoint prices and masses to all scales
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {ν μ : Measure ℝ} {a s T : ℝ}

theorem Solves.normalize (hn : Solves ν a T) (ha : 0 < a) :
    Solves (dilate a⁻¹ ν) 1 (a*T) := by
  have he := hn.scale (inv_pos.mpr ha)
  rwa [inv_mul_cancel₀ ha.ne',div_inv_eq_mul,mul_comm T] at he

theorem atom_dilation (ν : Measure ℝ) (hs : 0 < s) (x : ℝ) :
    (dilate s ν).real {s*x} = ν.real {x} := by
  have he : (fun y ↦ s*y) ⁻¹' ({s*x} : Set ℝ) = {x} := by
    ext y
    simp [hs.ne']
  rw [Measure.real_def,dilate,Measure.map_apply (by fun_prop) (measurableSet_singleton _),he,
    Measure.real_def]

theorem shared_data (hn : Solves ν a T) (hm : Solves μ a T) (ha : 0 < a) (ht : 0 < T) :
    ν.real {0} = μ.real {0} ∧ ‖charFun ν T‖ = ‖charFun μ T‖ := by
  obtain ⟨L,hL⟩ := (hn.normalize ha).priced (mul_pos ha ht)
  have he := hL.common_mass (hm.normalize ha)
  have hx := atom_dilation ν (inv_pos.mpr ha) 0
  have hy := atom_dilation μ (inv_pos.mpr ha) 0
  rw [mul_zero] at hx hy
  have hz := hL.balance.symm.trans (hL.endpoint (hm.normalize ha))
  rw [dilate,dilate,charFun_map_mul,charFun_map_mul,inv_mul_cancel_left₀ ha.ne'] at hz
  exact ⟨hx.symm.trans (he.symm.trans hy),sub_right_inj.mp hz⟩

theorem Solves.initial_bound (hn : Solves ν a T) (ha : 0 < a) (ht : 0 < T) :
    1/(1+21*max 1 (a*T)) ≤ ν.real {0} := by
  obtain ⟨L,hL⟩ := (hn.normalize ha).priced (mul_pos ha ht)
  have he := atom_dilation ν (inv_pos.mpr ha) 0
  rw [mul_zero] at he
  exact (hL.initial_floor hL.solves).trans_eq he

theorem common_grid (ha : 0 < a) (ht : 0 < T) :
    ∃ S : Finset ℝ, (S.card:ℝ) ≤ 1 + 696*max 1 (a*T) ∧
      0 ∈ S ∧ (∀ x ∈ S, x ∈ Ico (0:ℝ) (512*max a (1/T))) ∧
      ∀ {μ : Measure ℝ}, Solves μ a T → ∀ᵐ x ∂μ, x ∈ S := by
  obtain ⟨ν,hν⟩ := unit_exists (a*T)
  obtain ⟨L,hn⟩ := hν.priced (mul_pos ha ht)
  obtain ⟨S,hc,he,hb,hS⟩ := hn.finite_contacts
  have hx : a*reach (a*T) = 512*max a (1/T) := by
    rw [reach]
    rcases le_total 1 (a*T) with h|h
    · rw [min_eq_left h,max_eq_left ((div_le_iff₀ ht).mpr h),div_one,mul_comm]
    rw [min_eq_right h,max_eq_right ((le_div_iff₀ ht).mpr h)]
    field_simp
  refine ⟨S.image (fun x ↦ a*x),
    (Nat.cast_le.mpr Finset.card_image_le).trans hc,?_,?_,?_⟩
  · exact Finset.mem_image.mpr ⟨0,(he 0).mpr ⟨le_rfl,hn.origin⟩,mul_zero _⟩
  · intro x h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    exact ⟨mul_nonneg ha.le ((he z).mp hz).1,
      (mul_lt_mul_of_pos_left (hb z hz) ha).trans_eq hx⟩
  intro μ hm
  have hl := hS (hm.normalize ha)
  have hu : ∀ᵐ x ∂μ, a⁻¹*x ∈ S :=
    (ae_map_iff (by fun_prop : AEMeasurable (fun x : ℝ ↦ a⁻¹*x) μ)
      (show MeasurableSet {x | x ∈ S} from S.measurableSet)).mp hl
  exact hu.mono fun x h ↦ Finset.mem_image.mpr ⟨_,h,mul_inv_cancel_left₀ ha.ne' x⟩

end Cutoff

end MathPapers.FiniteBandFourierOptimization
