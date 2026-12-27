-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Median
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# The geometric kernel for the dyadic scales
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment.Dyadic
open Finset

def ratio := (2 : ℝ) ^ (1 / 4 : ℝ)
def scale (j : ℕ) := ratio ^ j
def w (j k : ℕ) := ratio⁻¹ ^ (j-k+(k-j))
def A := 2 * (1 - ratio⁻¹)⁻¹

theorem ratio_gt : 1 < ratio := Real.one_lt_rpow (by norm_num) (by norm_num)
theorem ratio_pos : 0 < ratio := zero_lt_one.trans ratio_gt
theorem ratio_inv : ratio⁻¹ < 1 := inv_lt_one_of_one_lt₀ ratio_gt
theorem A_pos : 0 < A := mul_pos zero_lt_two (inv_pos.mpr (sub_pos.mpr ratio_inv))
theorem scale_pos (j : ℕ) : 0 < scale j := pow_pos ratio_pos _
theorem w_pos (j k : ℕ) : 0 < w j k := pow_pos (inv_pos.mpr ratio_pos) _
theorem w_symm (j k : ℕ) : w j k = w k j := by rw [w, w, add_comm]

theorem scale_fourth (j : ℕ) : scale j ^ 4 = (2 : ℝ)^j := by
  rw [scale, ← pow_mul, Nat.mul_comm, pow_mul]
  have he : ratio ^ 4 = 2 := by
    rw [ratio, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [he]

theorem w_lower {j k : ℕ} (h : k ≤ j) : w j k = scale k / scale j := by
  rw [w, Nat.sub_eq_zero_of_le h, add_zero, inv_pow, pow_sub₀ _ ratio_pos.ne' h,
    ← div_eq_mul_inv, inv_div, scale, scale]

theorem w_upper {j k : ℕ} (h : j ≤ k) : w j k = scale j / scale k := by
  rw [w_symm, w_lower h]

theorem row_bound (s : Finset ℕ) (j : ℕ) : ∑ k ∈ s, w j k ≤ A := by
  have hp := (inv_pos.mpr ratio_pos).le
  have he (u : Finset ℕ) : ∑ k ∈ u, ratio⁻¹ ^ k ≤ (1 - ratio⁻¹)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hp ratio_inv]
    exact (summable_geometric_of_lt_one hp ratio_inv).sum_le_tsum u
      (fun _ _ ↦ pow_nonneg hp _)
  rw [← sum_filter_add_sum_filter_not s (· ≤ j), A, two_mul]
  apply add_le_add
  · let u := s.filter (· ≤ j)
    have hi : Set.InjOn (fun k ↦ j-k) (↑u : Set ℕ) := by
      intro k hk l hl hkl
      have hk' : k ≤ j := (mem_filter.mp hk).2
      have hl' : l ≤ j := (mem_filter.mp hl).2
      dsimp at hkl
      omega
    refine le_trans (le_of_eq ?_) (he (u.image (fun k ↦ j-k)))
    rw [sum_image hi]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [w, Nat.sub_eq_zero_of_le (mem_filter.mp hk).2, add_zero]
  · let u := s.filter (fun k ↦ ¬k ≤ j)
    have hi : Set.InjOn (fun k ↦ k-j) (↑u : Set ℕ) := by
      intro k hk l hl hkl
      have hk' : ¬k ≤ j := (mem_filter.mp hk).2
      have hl' : ¬l ≤ j := (mem_filter.mp hl).2
      dsimp at hkl
      omega
    refine le_trans (le_of_eq ?_) (he (u.image (fun k ↦ k-j)))
    rw [sum_image hi]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [w, Nat.sub_eq_zero_of_le (le_of_not_ge (mem_filter.mp hk).2), zero_add]

theorem weighted_sq (s : Finset ℕ) (j : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ s, f k)^2 ≤ A * ∑ k ∈ s, (f k)^2 / w j k := by
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun k _ ↦ (w_pos j k).le)
    (g := fun k ↦ (f k)^2 / w j k) (fun k _ ↦ div_nonneg (sq_nonneg _) (w_pos j k).le)
    (fun k _ ↦ (mul_div_cancel₀ _ (w_pos j k).ne').symm.le)).trans ?_
  exact mul_le_mul_of_nonneg_right (row_bound s j)
    (sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (w_pos j k).le)

def average (s : Finset ℕ) (r : ℕ → ℝ) (j : ℕ) := ∑ k ∈ s, w j k * r k ^ 2

theorem average_nonneg (s : Finset ℕ) (r : ℕ → ℝ) (j : ℕ) : 0 ≤ average s r j :=
  sum_nonneg fun k _ ↦ mul_nonneg (w_pos j k).le (sq_nonneg _)

theorem average_sq (s : Finset ℕ) (r : ℕ → ℝ) :
    ∑ j ∈ s, average s r j ^ 2 ≤ A ^ 2 * ∑ k ∈ s, r k ^ 4 := by
  have hp := A_pos
  calc
    _ ≤ ∑ j ∈ s, A * ∑ k ∈ s, w j k * r k ^ 4 := by
      refine sum_le_sum fun j _ ↦ (weighted_sq s j (fun k ↦ w j k * r k^2)).trans_eq ?_
      congr 1
      refine sum_congr rfl fun k _ ↦ ?_
      have hw := w_pos j k
      field_simp
    _ = A * ∑ k ∈ s, (∑ j ∈ s, w k j) * r k ^ 4 := by
      rw [← mul_sum, sum_comm]
      congr 1
      refine sum_congr rfl fun k _ ↦ ?_
      rw [sum_mul]
      exact sum_congr rfl fun j _ ↦ by rw [w_symm j k]
    _ ≤ _ := by
      rw [sq, mul_assoc]
      conv_rhs => rhs; rw [mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right (row_bound s k) (by positivity)) hp.le

end FareyFourthMoment.Dyadic
