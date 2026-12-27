-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.FineCut
import Mathlib.Tactic

/-!
# A small rotation step controls its own sum after multiplication by the step
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Finset

def secondSaw (x : ℝ) := Int.fract x * (Int.fract x - 1)

theorem secondSaw_range (x : ℝ) : -1 ≤ secondSaw x ∧ secondSaw x ≤ 0 := by
  unfold secondSaw
  constructor
  · nlinarith [sq_nonneg (Int.fract x - 1/2)]
  · exact mul_nonpos_of_nonneg_of_nonpos (Int.fract_nonneg _) (by linarith [Int.fract_lt_one x])

theorem secondSaw_step (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    2*y*saw (x+y)-y^2 ≤ secondSaw (x+y) - secondSaw x ∧
    secondSaw (x+y) - secondSaw x ≤ 2*y*saw x+y^2 := by
  let k := ⌊x+y⌋ - ⌊x⌋
  have hk : 0 ≤ k := sub_nonneg.mpr (Int.floor_mono (by linarith))
  have he : Int.fract (x+y) = Int.fract x + y - k := by
    unfold Int.fract k
    push_cast
    ring
  have hl : 0 ≤ (k : ℝ) * ((k : ℝ)+1-2*Int.fract x) ∧
      0 ≤ (k : ℝ)*((k : ℝ)-1+2*Int.fract (x+y)) := by
    rcases hk.eq_or_lt with h | h
    · simp [← h]
    have h₁ : (1 : ℝ) ≤ k := by exact_mod_cast h
    constructor <;> apply mul_nonneg (by linarith : 0 ≤ (k : ℝ)) <;>
      linarith [Int.fract_lt_one x,Int.fract_nonneg (x+y)]
  unfold secondSaw saw
  rw [he] at hl ⊢
  constructor <;> linarith [hl.1,hl.2]

private theorem sums_step {y : ℝ} (hy : 0 ≤ y) (m : ℕ) :
    2*y*rotation m y - m*y^2 ≤ secondSaw (m*y) ∧
    secondSaw (m*y) ≤ 2*y*(rotation m y + saw 0 - saw (m*y)) + m*y^2 := by
  induction m with
  | zero => simp [secondSaw,rotation]
  | succ m ih =>
    have hh : rotation (m+1) y = rotation m y + saw (m*y+y) := by
      rw [rotation,rotation,SecondMoment.sum_Icc_one_eq_sum_range,
        SecondMoment.sum_Icc_one_eq_sum_range,sum_range_succ,Nat.cast_add_one,add_mul,one_mul]
    rw [hh,Nat.cast_add_one,add_mul (m : ℝ) 1 y,one_mul]
    obtain ⟨hl,hu⟩ := secondSaw_step (m*y) hy
    constructor <;> linarith [ih.1,ih.2]

theorem weighted_rotation (m : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |y * rotation m y| ≤ 1 + m*y^2 := by
  obtain ⟨hl,hu⟩ := sums_step hy.1 m
  have hd : saw 0 - saw (m*y) ≤ 0 := by simp [saw,Int.fract_nonneg]
  obtain ⟨ha,hb⟩ := secondSaw_range (m*y)
  rw [abs_le]
  have h₀ : (0 : ℝ) ≤ m*y^2 := by positivity
  constructor <;> linarith [mul_nonpos_of_nonneg_of_nonpos hy.1 hd]

open scoped ArithmeticFunction.Moebius

theorem weighted_cut (n B : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |y * cut n B y| ≤ (B : ℝ) + n*y^2*(1+Real.log B) := by
  rw [cut,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ Icc 1 B, ((1 : ℝ) + n*y^2*(1/(d : ℝ))) := by
      refine sum_le_sum fun d hd ↦ ?_
      have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      rw [mul_left_comm,abs_mul]
      refine (mul_le_mul hμ (weighted_rotation (n/d) hy) (abs_nonneg _) zero_le_one).trans ?_
      rw [one_mul]
      exact add_le_add_right ((mul_le_mul_of_nonneg_right (div_nat_le n d (mem_Icc.mp hd).1)
        (sq_nonneg y)).trans_eq (by ring)) _
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_one,← mul_sum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (harmonic_prefix _) (by positivity)) _

end FareyFourthMoment
