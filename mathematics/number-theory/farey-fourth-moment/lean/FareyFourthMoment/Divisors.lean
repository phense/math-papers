-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Truncation
import Mathlib.Tactic

/-!
# An initial-segment estimate for the gcd kernel

Expand a majorant over common divisors before summing in the two frequencies.
No extremal estimate for an arbitrary set of frequencies is needed.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment.Dyadic
open Finset

private def entry (d a : ℕ) : ℝ := if d ∣ a then (d : ℝ) / a else 0

private lemma entry_nonneg (d a : ℕ) : 0 ≤ entry d a := by unfold entry; split <;> positivity

private lemma column (K : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ∑ a ∈ Icc 1 K, entry d a = ∑ n ∈ Icc 1 (K/d), 1 / (n : ℝ) := by
  simp only [entry, ← sum_filter]
  symm
  apply sum_bij' (fun n _ ↦ d*n) (fun a _ ↦ a/d)
  · intro n hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hl,by
      simpa only [Nat.mul_comm d] using (Nat.le_div_iff_mul_le hd).mp hu⟩,dvd_mul_right _ _⟩
  · intro a ha
    obtain ⟨ha',hda⟩ := mem_filter.mp ha
    obtain ⟨hl,hu⟩ := mem_Icc.mp ha'
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hda) hd,Nat.div_le_div_right hu⟩
  · intro n _
    exact Nat.mul_div_cancel_left _ hd
  · intro a ha
    exact Nat.mul_div_cancel' (mem_filter.mp ha).2
  · intro n hn
    have hn' := (mem_Icc.mp hn).1
    rw [Nat.cast_mul]
    field_simp

private lemma harmonic (m : ℕ) :
    ∑ n ∈ Icc 1 m, 1 / (n : ℝ) ≤ 4 * (m : ℝ) ^ (1 / 4 : ℝ) := by
  refine le_trans (sum_le_sum ?_) ((power_prefix (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num) m).trans_eq (by ring))
  intro n hn
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (mem_Icc.mp hn).1) (by norm_num)

private lemma column_sq (K : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (∑ a ∈ Icc 1 K, entry d a) ^ 2 ≤
      16 * (K : ℝ) ^ (1/2 : ℝ) * (d : ℝ) ^ ((1/2 : ℝ) - 1) := by
  rw [column K hd]
  refine (pow_le_pow_left₀ (by positivity) (harmonic _) 2).trans ?_
  calc
    _ ≤ (4 * ((K : ℝ)/d) ^ (1/4 : ℝ))^2 := by gcongr; exact div_nat_le K d hd
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
        show (1/4 : ℝ) * (2 : ℕ) = 1/2 by norm_num,
        Real.div_rpow (by positivity) (by positivity),
        show (1/2 : ℝ)-1 = -(1/2) by ring, Real.rpow_neg (by positivity)]
      ring

theorem gcd_sum (K : ℕ) :
    ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K, (a.gcd b : ℝ)^2 / ((a : ℝ)*b) ≤ 32 * (K : ℝ) := by
  calc
    _ ≤ ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K, ∑ d ∈ Icc 1 K, entry d a * entry d b := by
      refine sum_le_sum fun a ha ↦ sum_le_sum fun b _ ↦ ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp ha
      have hm : a.gcd b ∈ Icc 1 K := mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left b hl,
        (Nat.le_of_dvd hl (Nat.gcd_dvd_left a b)).trans hu⟩
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun d ↦ entry d a * entry d b)
        (fun d _ ↦ mul_nonneg (entry_nonneg _ _) (entry_nonneg _ _)) hm)
      simp [entry, Nat.gcd_dvd_left, Nat.gcd_dvd_right, div_mul_div_comm, sq]
    _ = ∑ d ∈ Icc 1 K, (∑ a ∈ Icc 1 K, entry d a)^2 := by
      conv_lhs => arg 2; ext a; rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun d _ ↦ ?_
      rw [sq, sum_mul_sum]
    _ ≤ ∑ d ∈ Icc 1 K, 16 * (K : ℝ) ^ (1/2 : ℝ) * (d : ℝ) ^ ((1/2 : ℝ) - 1) :=
      sum_le_sum fun d hd ↦ column_sq K (mem_Icc.mp hd).1
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (power_prefix (by norm_num : (0 : ℝ) < 1/2)
        (by norm_num) K) (by positivity : 0 ≤ 16 * (K : ℝ) ^ (1/2 : ℝ))).trans_eq ?_
      rw [← Real.sqrt_eq_rpow]
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) K)]

end FareyFourthMoment.Dyadic
