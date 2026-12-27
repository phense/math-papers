-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Transfer
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-!
# Comparing N and 2N near zero without a hypothesis

An odd term lies between two consecutive even arguments. The one-sided
slope inequality leaves a telescoping endpoint for the upper estimate.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Finset
open scoped ArithmeticFunction.Moebius

def fractions (m : ℕ) (y : ℝ) : ℝ := ∑ k ∈ Icc 1 m, Int.fract ((k : ℝ) * y)

private theorem next_fraction (m : ℕ) (y : ℝ) :
    fractions (m+1) y = fractions m y + Int.fract (((m : ℝ)+1) * y) := by
  rw [fractions,fractions, SecondMoment.sum_Icc_one_eq_sum_range,
    SecondMoment.sum_Icc_one_eq_sum_range, sum_range_succ, Nat.cast_add_one]

private theorem middle_step (j : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    Int.fract (((j : ℝ)+1)*y) - y/2 ≤ Int.fract ((2*j+1)*(y/2)) ∧
    Int.fract ((2*j+1)*(y/2)) ≤ Int.fract ((j : ℝ)*y) + y/2 := by
  have hl := saw_step (show (2*(j : ℝ)+1)*(y/2) ≤ (j+1)*y by linarith)
  have hu := saw_step (show (j : ℝ)*y ≤ (2*j+1)*(y/2) by linarith)
  unfold saw at hl hu
  constructor <;> linarith

theorem even_fractions (j : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    -(j : ℝ)*y/2 ≤ fractions (2*j) (y/2) - 2*fractions j y ∧
    fractions (2*j) (y/2) - 2*fractions j y ≤ (j : ℝ)*y/2 - Int.fract ((j : ℝ)*y) := by
  induction j with
  | zero => simp [fractions]
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+1+1 by omega, next_fraction, next_fraction (2*j), next_fraction j]
    push_cast
    rw [show (2*(j : ℝ)+1+1)*(y/2) = (j+1)*y by ring]
    obtain ⟨hl,hu⟩ := middle_step j hy
    constructor <;> linarith [ih.1,ih.2]

theorem half_fractions (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    |fractions m (y/2) - 2*fractions (m/2) y| ≤ (m : ℝ)*y/2 := by
  let j := m/2
  change |fractions m (y/2) - 2*fractions j y| ≤ _
  obtain ⟨hl,hu⟩ := even_fractions j hy
  have hj : 0 ≤ (j : ℝ)*y := by positivity
  rcases (show m = 2*j ∨ m = 2*j+1 by dsimp only [j]; omega) with h | h
  · rw [h,abs_le]
    push_cast
    constructor <;> linarith [Int.fract_nonneg ((j : ℝ)*y)]
  · rw [h,next_fraction,abs_le]
    push_cast
    constructor <;> linarith [(middle_step j hy).2,Int.fract_nonneg ((2*(j : ℝ)+1)*(y/2))]

theorem harmonic_prefix (m : ℕ) :
    ∑ d ∈ Icc 1 m, (1 : ℝ) / d ≤ 1 + Real.log m := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
    using harmonic_le_one_add_log m

private theorem padded_discrepancy {n m : ℕ} (hm : n ≤ m) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Rat.fareyDiscrepancy n y = -∑ d ∈ Icc 1 m, (μ d : ℝ) * fractions (n/d) y := by
  rw [Rat.fareyDiscrepancy_eq_neg_sum_moebius_fract n hy.1 hy.2]
  congr 1
  refine sum_subset (Icc_subset_Icc le_rfl hm) ?_
  intro d hd hn
  have hc : n < d := lt_of_not_ge fun h ↦ hn (mem_Icc.mpr ⟨(mem_Icc.mp hd).1,h⟩)
  simp [Nat.div_eq_of_lt hc]

theorem double_discrepancy (N : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |Rat.fareyDiscrepancy (2*N) (y/2) - 2*Rat.fareyDiscrepancy N y| ≤
      N * y * (1 + Real.log ((2*N : ℕ) : ℝ)) := by
  have hy0 := hy.1
  rw [padded_discrepancy (le_refl (2*N)) (show y/2 ∈ Set.Icc (0 : ℝ) 1 from
    ⟨by linarith, by linarith [hy.2]⟩), padded_discrepancy (show N ≤ 2*N by omega) hy,
    mul_neg, neg_sub_neg, abs_sub_comm, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ Icc 1 (2*N), N * y * (1/(d : ℝ)) := by
      refine sum_le_sum fun d hd ↦ ?_
      have he : 2*N/d/2 = N/d := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm d 2, Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
      have hs := half_fractions (2*N/d) hy0
      rw [he] at hs
      have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      rw [mul_left_comm (2 : ℝ), ← mul_sub, abs_mul]
      refine (mul_le_mul hμ hs (abs_nonneg _) zero_le_one).trans ?_
      have hd' := (mem_Icc.mp hd).1
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (div_nat_le (2*N) d hd') hy0)
        (by norm_num : (0 : ℝ) ≤ 2)) zero_le_one).trans_eq ?_
      push_cast
      ring
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (harmonic_prefix _) (by positivity)

theorem double_zero {N : ℕ} (hN : 1 ≤ N) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |U (2*N) (y/2) - U N y| ≤ y/2 * (1 + Real.log ((2*N : ℕ) : ℝ)) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have he : U (2*N) (y/2) - U N y =
      (Rat.fareyDiscrepancy (2*N) (y/2) - 2*Rat.fareyDiscrepancy N y) / (2*(N : ℝ)) := by
    rw [U,U,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  rw [he,abs_div,abs_of_pos (by positivity : 0 < 2*(N : ℝ))]
  exact (div_le_div_of_nonneg_right (double_discrepancy N hy) (by positivity :
    0 ≤ 2*(N : ℝ))).trans_eq (by field_simp)

end FareyFourthMoment
