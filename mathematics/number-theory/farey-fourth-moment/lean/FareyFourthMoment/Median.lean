-- SPDX-License-Identifier: CC-BY-4.0
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# A fourth-power inequality at a weighted median

At the first index where the prefix has at least half the mass, the
inclusive suffix also has at least half the mass. Zero entries cost nothing.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment.Dyadic
open Finset

def lower (s : Finset ℕ) (j : ℕ) := s.filter (· ≤ j)
def upper (s : Finset ℕ) (j : ℕ) := s.filter (j ≤ ·)

theorem median {s : Finset ℕ} (hs : s.Nonempty) (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) :
    ∃ j ∈ s, (∑ k ∈ s, a k) ≤ 2 * ∑ k ∈ lower s j, a k ∧
      (∑ k ∈ s, a k) ≤ 2 * ∑ k ∈ upper s j, a k := by
  let G := s.filter fun j ↦ (∑ k ∈ s, a k) ≤ 2 * ∑ k ∈ lower s j, a k
  have ht := sum_nonneg (s := s) (fun k _ ↦ ha k)
  have hg : G.Nonempty := by
    refine ⟨s.max' hs,mem_filter.mpr ⟨max'_mem _ _,?_⟩⟩
    have he : lower s (s.max' hs) = s := filter_true_of_mem fun _ h ↦ le_max' _ _ h
    rw [he]
    linarith
  let j := G.min' hg
  have hj : j ∈ G := min'_mem _ _
  refine ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2,?_⟩
  let L := s.filter (fun k ↦ ¬j ≤ k)
  have hsplit : (∑ k ∈ upper s j, a k) + (∑ k ∈ L, a k) = ∑ k ∈ s, a k :=
    sum_filter_add_sum_filter_not s (j ≤ ·) a
  by_contra! h
  have hL : L.Nonempty := by
    by_contra! h0
    rw [h0, sum_empty] at hsplit
    linarith
  let i := L.max' hL
  have hi : i ∈ L := max'_mem _ _
  have he : L ⊆ lower s i := fun k hk ↦ mem_filter.mpr ⟨(mem_filter.mp hk).1, le_max' _ _ hk⟩
  have hsum := sum_le_sum_of_subset_of_nonneg he (fun k _ _ ↦ ha k)
  have good : i ∈ G := mem_filter.mpr ⟨(mem_filter.mp hi).1,by linarith⟩
  exact (mem_filter.mp hi).2 (min'_le _ _ good)

theorem median_bound (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ s, f k)^4 ≤ 16 * ∑ j ∈ s,
      (∑ k ∈ lower s j, |f k|)^2 * (∑ k ∈ upper s j, |f k|)^2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨j,hj,hlo,hhi⟩ := median hs (fun k ↦ |f k|) (fun _ ↦ abs_nonneg _)
  let L := ∑ k ∈ lower s j, |f k|
  let R := ∑ k ∈ upper s j, |f k|
  have hm := abs_sum_le_sum_abs f s
  have hl : |∑ k ∈ s, f k| ≤ 2 * L := hm.trans hlo
  have hr : |∑ k ∈ s, f k| ≤ 2 * R := hm.trans hhi
  calc
    _ = |∑ k ∈ s, f k|^2 * |∑ k ∈ s, f k|^2 := by rw [sq_abs]; ring
    _ ≤ (2*L)^2 * (2*R)^2 :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hl 2) (pow_le_pow_left₀ (abs_nonneg _) hr 2)
        (sq_nonneg _) (sq_nonneg _)
    _ = 16 * (L^2 * R^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (single_le_sum
      (f := fun i ↦ (∑ k ∈ lower s i, |f k|)^2 * (∑ k ∈ upper s i, |f k|)^2)
      (fun _ _ ↦ by positivity) hj) (by norm_num)

end FareyFourthMoment.Dyadic
