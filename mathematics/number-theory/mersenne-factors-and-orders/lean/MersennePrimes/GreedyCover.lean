module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Average over nonzero residues, with an explicit cost for divisors of each multiplier. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

@[expose] def miss (s k : ℕ) : ℝ := if s ∣ k then 1 else 1 - 1/(s:ℝ)

theorem residue_average {s : ℕ} (hs : 0 < s) (k : ℕ) (w : ℝ) :
    (∑ r ∈ range s, if s ∣ k ∨ k%s ≠ r then w else 0) = s * (miss s k * w) := by
  by_cases hk : s ∣ k
  · simp [miss,hk]
  simp only [hk,false_or,miss,ite_false]
  rw [← sum_filter]
  have he : (range s).filter (fun r ↦ k%s ≠ r) = (range s).erase (k%s) := by
    ext r
    simp [ne_comm,and_comm]
  rw [he,sum_const,card_erase_of_mem (mem_range.mpr (Nat.mod_lt k hs)),card_range,
    nsmul_eq_mul,Nat.cast_sub hs,Nat.cast_one]
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  field_simp

theorem choose_residue {s : ℕ} (hs : 0 < s) (K : Finset ℕ) (w : ℕ → ℝ) :
    ∃ r ∈ range s, ∑ k ∈ K.filter (fun k ↦ s ∣ k ∨ k%s ≠ r), w k ≤
      ∑ k ∈ K, miss s k * w k := by
  by_contra! h
  have hh := sum_lt_sum_of_nonempty (show (range s).Nonempty from ⟨0,mem_range.mpr hs⟩) h
  simp_rw [sum_filter] at hh
  rw [sum_comm (s := range s) (t := K)
    (f := fun r k ↦ if s ∣ k ∨ k%s ≠ r then w k else 0)] at hh
  simp_rw [residue_average hs] at hh
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum] at hh
  exact hh.false

@[expose] def missed (S : Finset ℕ) (u : ℕ → ℕ) (K : Finset ℕ) : Finset ℕ :=
  K.filter fun k ↦ ∀ s ∈ S, ¬ k ≡ u s [MOD s]

theorem greedy_cover (S : Finset ℕ) (hS : ∀ s ∈ S, 1 < s) (K : Finset ℕ) :
    ∃ u : ℕ → ℕ, (∀ s ∈ S, ¬ s ∣ u s) ∧
      ((missed S u K).card : ℝ) ≤ ∑ k ∈ K, ∏ s ∈ S, miss s k := by
  induction S using Finset.induction_on generalizing K with
  | empty => exact ⟨fun _ ↦ 1,by simp,by simp [missed]⟩
  | @insert s S hs ih =>
    have hp := hS s (mem_insert_self _ _)
    have hp' : 0 < s := by omega
    obtain ⟨r,hr,hcost⟩ := choose_residue hp' K (fun k ↦ ∏ t ∈ S, miss t k)
    obtain ⟨v,hv,hcard⟩ := ih (fun t ht ↦ hS t (mem_insert_of_mem ht))
      (K.filter (fun k ↦ s ∣ k ∨ k%s ≠ r))
    let u := fun t ↦ if t = s then (if r = 0 then 1 else r) else v t
    have hu : ∀ t ∈ S, u t = v t := fun t ht ↦
      ite_eq_right (fun he : t = s ↦ hs (he ▸ ht))
    refine ⟨u,?_,?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl | ht'
      · have hr' := mem_range.mp hr
        simp only [u,ite_true]
        split
        · exact Nat.not_dvd_of_pos_of_lt one_pos hp
        · exact Nat.not_dvd_of_pos_of_lt (by omega) hr'
      rw [hu t ht']
      exact hv t ht'
    simp_rw [prod_insert hs]
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hcard.trans hcost)
    intro k hk
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨h₁,?_⟩,?_⟩
    · by_cases hr0 : r = 0
      · exact Or.imp (fun h ↦ Nat.dvd_of_mod_eq_zero (h.trans hr0)) id (eq_or_ne (k%s) r)
      right
      intro he
      apply h₂ s (mem_insert_self _ _)
      simpa only [u,ite_true,ite_eq_right hr0,Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hr)] using he
    · intro t ht
      rw [← hu t ht]
      exact h₂ t (mem_insert_of_mem ht)

end MersennePrimes
