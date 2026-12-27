-- SPDX-License-Identifier: CC-BY-4.0
-- The finite-set counting argument follows Peter Hense, SmoothingResearch.ExactSizes.
-- See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Contacts.CommonGrid
public import FiniteBandFourierOptimization.Concentration.Estimate
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Data.Set.Card

/-!
# Support and concentration at all positive means and bandwidths

The same finite set contains the topological supports of all minimizers.
The concentration bounds apply even to approximate minimizers with no
discreteness hypothesis.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology

namespace MathPapers.FiniteBandFourierOptimization.Cutoff

open Plane

variable {μ ν : Measure ℝ} {a T ε : ℝ}

theorem interval_dilation (ν : Measure ℝ) (ha : 0 < a) (T x : ℝ) :
    (dilate a⁻¹ ν).real (Icc (a⁻¹*x-1/(a*T)) (a⁻¹*x+1/(a*T))) =
      ν.real (Icc (x-1/T) (x+1/T)) := by
  have he : (fun y ↦ a⁻¹*y) ⁻¹' Icc (a⁻¹*x-1/(a*T)) (a⁻¹*x+1/(a*T)) =
      Icc (x-1/T) (x+1/T) := by
    have hh : 1/(a*T) = a⁻¹*(1/T) := by simp [mul_comm]
    ext y
    rw [hh, ← mul_sub, ← mul_add, mem_preimage, mem_Icc, mem_Icc,
      mul_le_mul_iff_right₀ (inv_pos.mpr ha), mul_le_mul_iff_right₀ (inv_pos.mpr ha)]
  rw [Measure.real_def, dilate, Measure.map_apply (by fun_prop) measurableSet_Icc,
    he, Measure.real_def]

/-- An additive error of ε/(aT) is allowed, measured against all feasible competitors. -/
theorem concentration (ha : 0 < a) (_ht : 0 < T) (hε : 0 ≤ ε) (hn : LawAt ν a)
    (hc : ∀ {μ : Measure ℝ}, LawAt μ a → shortCost ν T ≤ shortCost μ T + ε/(a*T)) (x : ℝ) :
    ν.real {x} ≤ (2048+128*ε)/max 1 (a*T) ∧
    ν.real (Icc (x-1/T) (x+1/T)) ≤ (4096+256*ε)/max 1 (a*T) := by
  have := hn.1
  rcases le_total (a*T) 1 with h|h
  · rw [max_eq_left h, div_one, div_one]
    have hb (s : Set ℝ) : ν.real s ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    exact ⟨(hb _).trans (by linarith), (hb _).trans (by linarith)⟩
  rw [max_eq_right h]
  have hs := inv_pos.mpr ha
  have hl := hn.dilate hs
  rw [inv_mul_cancel₀ ha.ne'] at hl
  obtain ⟨p,hp⟩ := exists_best
  obtain ⟨hm,hf,he⟩ := hp.1.optimizer_law one_pos
  have hm' := hm.dilate ha
  rw [mul_one] at hm'
  have hd := scale_difference hn hm' hs T
  rw [div_inv_eq_mul, mul_comm T, dilate_inverse ha] at hd
  have hv : shortCost (dilate a⁻¹ ν) (a*T) ≤ fullValue + ε/(a*T) := by
    have hu := (short_upper hf h).trans_eq he
    rw [log_one, sub_zero, ← hp.value_eq] at hu
    linarith only [hd, hu, hc hm']
  rw [← atom_dilation ν hs x, ← interval_dilation ν ha T x]
  exact ⟨Fejer.sublevel_atom hl h hv _, Fejer.sublevel_interval hl h hv _⟩

theorem Solves.concentration (hn : Solves ν a T) (ha : 0 < a) (ht : 0 < T) (x : ℝ) :
    ν.real {x} ≤ 2048/max 1 (a*T) ∧
    ν.real (Icc (x-1/T) (x+1/T)) ≤ 4096/max 1 (a*T) := by
  have hh := Cutoff.concentration ha ht (le_refl 0) hn.law
    (fun hμ ↦ by simpa using hn.least hμ) x
  simpa using hh

theorem Solves.count (hn : Solves ν a T) (ha : 0 < a) (ht : 0 < T)
    (R : Finset ℝ) (hr : ν.real (R : Set ℝ) = 1) : max 1 (a*T) ≤ (R.card:ℝ)*2048 := by
  have := hn.law.1
  have he := measureReal_biUnion_finset_le (μ:=ν) R (fun x ↦ {x})
  rw [show (⋃ x ∈ R, ({x} : Set ℝ)) = (R : Set ℝ) by ext; simp,hr] at he
  have hh := he.trans (Finset.sum_le_sum (s:=R) fun x _ ↦ (hn.concentration ha ht x).1)
  simpa only [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,
    le_div_iff₀ (lt_max_of_lt_left one_pos),one_mul] using hh

theorem real_of_full [IsProbabilityMeasure ν] {S : Set ℝ} (hS : ∀ᵐ x ∂ν, x ∈ S) :
    ν.real S = 1 := by
  have hb : S =ᵐ[ν] univ := hS.mono fun _ h ↦ iff_of_true h (mem_univ _)
  rw [Measure.real_def,measure_congr hb,measure_univ,ENNReal.toReal_one]

/-- The original finite-set formulation with a numerical witness for the constant. -/
theorem exact_sizes :
    ∃ C ≥ 1, ∀ {a T : ℝ}, 0 < a → 0 < T →
      (∃ ν : Measure ℝ, Solves ν a T) ∧
      (∃ S : Finset ℝ, (S.card:ℝ) ≤ 1 + 262144*max 1 (a*T) ∧
        ∀ {ν : Measure ℝ}, Solves ν a T → ν.real (S : Set ℝ) = 1) ∧
      ∀ {ν : Measure ℝ}, Solves ν a T →
        1/(1+40*max 1 (a*T)) ≤ ν.real {0} ∧ (∀ x, ν.real {x} ≤ C/max 1 (a*T)) ∧
        ∀ S : Finset ℝ, ν.real (S : Set ℝ) = 1 → max 1 (a*T) ≤ (S.card:ℝ)*C := by
  refine ⟨2048,by norm_num,?_⟩
  intro a T ha ht
  obtain ⟨S,hS,_,_,hm⟩ := common_grid ha ht
  have hD : 0 ≤ max 1 (a*T) := by positivity
  refine ⟨exists_solution ha T,⟨S,by linarith only [hS,hD],?_⟩,?_⟩
  · intro ν hn
    have := hn.law.1
    exact real_of_full (hm hn)
  intro ν hn
  refine ⟨le_trans ?_ (hn.initial_bound ha ht), fun x ↦ (hn.concentration ha ht x).1,
    hn.count ha ht⟩
  exact one_div_le_one_div_of_le (by positivity) (by linarith only [hD])

/-- All optimal supports lie in a single finite set. -/
theorem common_support (ha : 0 < a) (ht : 0 < T) :
    ∃ S : Finset ℝ, (S.card:ℝ) ≤ 1 + 696*max 1 (a*T) ∧
      0 ∈ S ∧ (S : Set ℝ) ⊆ Ico (0:ℝ) (512*max a (1/T)) ∧
      ∀ {ν : Measure ℝ}, Solves ν a T → ν.support ⊆ (S : Set ℝ) := by
  obtain ⟨S,hS,hz,hb,hm⟩ := common_grid ha ht
  refine ⟨S,hS,hz,fun x hx ↦ hb x hx,?_⟩
  intro ν hn
  exact Measure.support_subset_of_isClosed S.finite_toSet.isClosed (hm hn)

theorem Solves.origin_mem (hn : Solves ν a T) (ha : 0 < a) (ht : 0 < T) :
    0 ∈ ν.support := by
  have hp := (show 0 < 1/(1+21*max 1 (a*T)) by positivity).trans_le (hn.initial_bound ha ht)
  by_contra h
  have hz : ν {0} = 0 := measure_eq_zero_iff_ae_notMem.mpr
    ((show ∀ᵐ x ∂ν, x ∈ ν.support from Measure.support_mem_ae).mono fun _ hx hx' ↦
      h ((mem_singleton_iff.mp hx') ▸ hx))
  simp [Measure.real_def,hz] at hp

theorem Solves.two_points (hn : Solves ν a T) (ha : 0 < a) (ht : 0 < T)
    (hf : ν.support.Finite) : 2 ≤ ν.support.ncard := by
  have he : ∃ x ∈ ν.support, 0 ≠ x := by
    by_contra! h
    have hz : (fun x : ℝ ↦ x) =ᵐ[ν] (fun _ ↦ 0) :=
      (show ∀ᵐ x ∂ν, x ∈ ν.support from Measure.support_mem_ae).mono fun x hx ↦ (h x hx).symm
    have hm := hn.law.2.2.2
    rw [integral_congr_ae hz, integral_zero] at hm
    exact ha.ne hm
  exact (Set.one_lt_ncard hf).mpr ⟨0, hn.origin_mem ha ht, he⟩

/-- Both estimates refer to the topological support of the given measure. -/
theorem support_bounds (hn : Solves ν a T) (ha : 0 < a) (ht : 0 < T) :
    ν.support.Finite ∧ 0 ∈ ν.support ∧ 2 ≤ ν.support.ncard ∧
    max 1 (a*T)/2048 ≤ (ν.support.ncard:ℝ) ∧
    (ν.support.ncard:ℝ) ≤ 1 + 696*max 1 (a*T) := by
  have := hn.law.1
  obtain ⟨S,hS,_,_,hm⟩ := common_support ha ht
  have hf := S.finite_toSet.subset (hm hn)
  refine ⟨hf, hn.origin_mem ha ht, hn.two_points ha ht hf, ?_, ?_⟩
  · have hh : ν.real (hf.toFinset : Set ℝ) = 1 := by
      rw [Set.Finite.coe_toFinset]
      exact real_of_full Measure.support_mem_ae
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2048), Set.ncard_eq_toFinset_card _ hf]
    exact hn.count ha ht _ hh
  · have hu := Set.ncard_le_ncard (hm hn) S.finite_toSet
    rw [Set.ncard_coe_finset] at hu
    exact (Nat.cast_le.mpr hu).trans hS

theorem linear_size (hn : Solves ν a T) (ha : 0 < a) (ht : 0 < T) :
    (1+a*T)/4096 ≤ (ν.support.ncard:ℝ) ∧
    (ν.support.ncard:ℝ) ≤ 697*(1+a*T) := by
  obtain ⟨_,_,_,hl,hu⟩ := support_bounds hn ha ht
  have hm := mul_pos ha ht
  constructor
  · linarith only [hl, le_max_left (1:ℝ) (a*T), le_max_right (1:ℝ) (a*T)]
  · have hh : max 1 (a*T) ≤ 1+a*T := max_le (by linarith) (by linarith)
    linarith only [hu,hh,hm]

end MathPapers.FiniteBandFourierOptimization.Cutoff
