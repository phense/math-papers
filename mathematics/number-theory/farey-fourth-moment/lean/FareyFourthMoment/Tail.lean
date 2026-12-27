-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Limits
import Mathlib.Tactic

/-!
# The mass missed at a finite denominator cutoff

A telescoping majorant gives an explicit tail with the integral-test constant.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter Topology

def tail (Q : ℕ) : ℝ := ∑' k : ℕ, weight (k + (Q+1))

theorem weight_split (Q : ℕ) :
    (∑ q ∈ Finset.range (Q+1), weight q) + tail Q = ∑' q, weight q :=
  weight_summable.sum_add_tsum_nat_add (Q+1)

theorem tail_pos (Q : ℕ) : 0 < tail Q := by
  have he := (summable_nat_add_iff (f := weight) (Q+1)).mpr weight_summable
  exact he.tsum_pos (fun _ ↦ weight_nonneg _) 0 (weight_pos (by omega))

private def majorant (k : ℕ) : ℝ := 1 / (3 * (k : ℝ)^3)

private theorem step_le {k : ℕ} (hk : 0 < k) : weight (k+1) ≤ majorant k - majorant (k+1) := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  refine (weight_bound _).trans ?_
  unfold majorant
  rw [Nat.cast_add_one]
  field_simp
  nlinarith [sq_nonneg (k : ℝ)]

theorem tail_le {Q : ℕ} (hQ : 0 < Q) : tail Q ≤ 1 / (3 * (Q : ℝ)^3) := by
  have he := (summable_nat_add_iff (f := weight) (Q+1)).mpr weight_summable
  apply le_of_tendsto he.hasSum.tendsto_sum_nat
  refine Eventually.of_forall fun n ↦ ?_
  calc
    _ ≤ ∑ k ∈ Finset.range n, (majorant (k+Q) - majorant (k+1+Q)) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← Nat.add_assoc, show k+1+Q = k+Q+1 by omega]
      exact step_le (by omega)
    _ = majorant Q - majorant (n+Q) := by
      simpa only [zero_add] using Finset.sum_range_sub' (fun k ↦ majorant (k+Q)) n
    _ ≤ majorant Q := sub_le_self _ (by unfold majorant; positivity)

theorem atom_tail_le {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ B) {Q : ℕ} (hQ : 0 < Q) :
    |(∑' q, atom g q) - ∑ q ∈ Finset.range (Q+1), atom g q| ≤ B / (3 * (Q : ℝ)^3) := by
  have hs := (summable_nat_add_iff (f := atom g) (Q+1)).mpr (atom_summable hg)
  have hw := (summable_nat_add_iff (f := weight) (Q+1)).mpr weight_summable
  rw [← (atom_summable hg).sum_add_tsum_nat_add (Q+1), add_sub_cancel_left]
  have hts := norm_tsum_le_tsum_norm hs.norm
  simp only [Real.norm_eq_abs] at hts
  refine hts.trans ?_
  calc
    _ ≤ ∑' k : ℕ, B * weight (k+(Q+1)) :=
      hs.abs.tsum_le_tsum (fun _ ↦ atom_bound hb _) (hw.mul_left B)
    _ = B * tail Q := tsum_mul_left
    _ ≤ _ := by
      simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left (tail_le hQ) hB

theorem omitted_mass_of_cancellation (hcanc : Cancellation) (Q : ℕ) :
    2 * I * (∑' q, weight q) - 2 * I * (∑ q ∈ Finset.range (Q+1), weight q) = 2 * I * tail Q ∧
    0 < 2 * I * tail Q := by
  refine ⟨?_,mul_pos (mul_pos (by norm_num) (profile_pos_of_cancellation hcanc)) (tail_pos Q)⟩
  rw [← weight_split Q]
  ring

theorem omitted_mass_of_rh (rh : RiemannHypothesis) (Q : ℕ) :
    2 * I * (∑' q, weight q) - 2 * I * (∑ q ∈ Finset.range (Q+1), weight q) = 2 * I * tail Q ∧
    0 < 2 * I * tail Q :=
  omitted_mass_of_cancellation (cancellation_of_rh rh) Q

theorem finite_list_strict_of_cancellation (hcanc : Cancellation) (s : Finset ℕ) :
    2 * I * (∑ q ∈ s, weight q) < 2 * I * ∑' q, weight q := by
  refine mul_lt_mul_of_pos_left ?_ (mul_pos (by norm_num) (profile_pos_of_cancellation hcanc))
  let Q := s.sup id
  have hs : s ⊆ Finset.range (Q+1) := by
    intro q hq
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hq))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun q _ _ ↦ weight_nonneg q)).trans_lt ?_
  rw [← weight_split Q]
  exact lt_add_of_pos_right _ (tail_pos Q)

theorem finite_list_strict_of_rh (rh : RiemannHypothesis) (s : Finset ℕ) :
    2 * I * (∑ q ∈ s, weight q) < 2 * I * ∑' q, weight q :=
  finite_list_strict_of_cancellation (cancellation_of_rh rh) s

end FareyFourthMoment
