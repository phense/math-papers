module

public import MersennePrimes.JointTotient
import Mathlib.Tactic

/-! A prefix estimate with any decreasing weight, with the two required telescoping bounds. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

theorem jointPrefix_weight (f w : ℕ → ℝ) {C : ℝ}
    (hf : ∀ M : ℕ, ∑ k ∈ Icc 1 M, f k ≤ C*M)
    (hw : ∀ k : ℕ, 1 ≤ k → 0 ≤ w k) (hm : ∀ k : ℕ, 1 ≤ k → w (k+1) ≤ w k)
    {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Icc 1 K, f k*w k ≤ C*∑ k ∈ Icc 1 K, w k := by
  have aux (N : ℕ) (hN : 1 ≤ N) :
      ∑ k ∈ Icc 1 N, f k*w k + (C*N - ∑ k ∈ Icc 1 N, f k)*w N ≤
        C*∑ k ∈ Icc 1 N, w k := by
    induction N,hN using Nat.le_induction with
    | base => simp; linarith
    | succ M hM ih =>
      have he : Icc 1 (M+1) = insert (M+1) (Icc 1 M) := by
        ext k
        simp only [mem_Icc,mem_insert]
        omega
      have hl := mul_le_mul_of_nonneg_left (hm M hM) (sub_nonneg.mpr (hf M))
      rw [he,sum_insert (by simp),sum_insert (by simp),sum_insert (by simp),Nat.cast_add,
        Nat.cast_one]
      linarith
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hf K)) (hw K hK))).trans (aux K hK)

theorem jointPrefix_inv {K : ℕ} (hk : 1 ≤ K) :
    ∑ k ∈ Icc 1 K, (k:ℝ)⁻¹ ≤ log K+1 := by
  induction K,hk using Nat.le_induction with
  | base => simp
  | succ k h ih =>
    have h₀ : (0:ℝ) < k := Nat.cast_pos.mpr h
    have hu := log_le_sub_one_of_pos (div_pos h₀ (by positivity : 0 < (k:ℝ)+1))
    rw [log_div h₀.ne' (by positivity)] at hu
    have he : (k:ℝ)/(k+1)-1 = -((k:ℝ)+1)⁻¹ := by field_simp; ring
    rw [he] at hu
    rw [show Icc 1 (k+1) = insert (k+1) (Icc 1 k) by
      ext l; simp only [mem_Icc,mem_insert]; omega,sum_insert (by simp)]
    push_cast
    linarith

theorem jointPrefix_square {K : ℕ} (hk : 1 ≤ K) :
    ∑ k ∈ Icc 1 K, ((k:ℝ)^2)⁻¹ ≤ 2-(K:ℝ)⁻¹ := by
  induction K,hk using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    have h₀ : (0:ℝ) < k := Nat.cast_pos.mpr h
    have he : (((k:ℝ)+1)^2)⁻¹ ≤ (k:ℝ)⁻¹-((k:ℝ)+1)⁻¹ := by field_simp; linarith
    rw [show Icc 1 (k+1) = insert (k+1) (Icc 1 k) by
      ext l; simp only [mem_Icc,mem_insert]; omega,sum_insert (by simp)]
    push_cast
    linarith

end MersennePrimes
