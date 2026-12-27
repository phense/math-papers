-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.PairedScale
import Mathlib.Tactic

/-!
# Height at a center and distance-weighted height at zero
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Set

variable {n : ℕ} {Q L : ℝ}

theorem RangeBound.center_height (w : RangeBound n Q L) {a q : ℕ}
    (hq : 0 < q) (ha : Nat.Coprime a q) (haq : a ≤ q) (hqs : (q : ℝ) ≤ 8*Q) :
    |U n ((a : ℝ)/q)| ≤ 8*(L/Q) := by
  obtain ⟨B,hB,hb,hu,_⟩ := w.cutoff
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  have hx : (a : ℝ)/q ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hp).mpr (by exact_mod_cast haq)⟩
  have hd := cut_transfer n B hq ha (show (q : ℝ)*(a/q) = a+0 by
    rw [add_zero,mul_div_cancel₀ _ hp.ne']) le_rfl
  have hz : U n 0 = 0 := by simp [U,Rat.fareyDiscrepancy_zero_right]
  have h₀ := w.tail hB hb (left_mem_Icc.mpr zero_le_one)
  rw [hz,zero_add] at h₀
  have hy : |(cut n B 0 / n) / q| ≤ 3*(L/Q) := by
    rw [abs_div,Nat.abs_cast]
    exact (div_le_self (abs_nonneg _) (by exact_mod_cast hq : (1:ℝ) ≤ q)).trans h₀
  have hq' := w.qpos
  have hl := w.lpos
  have hv : |(cut n B ((a : ℝ)/q) - cut n B 0 / q)/n| ≤ 2*(L/Q) := by
    rw [abs_div,abs_of_pos w.npos,div_le_iff₀ w.npos,div_eq_mul_inv L,← mul_assoc,
      mul_right_comm (2*L) Q⁻¹,← div_eq_mul_inv,le_div_iff₀ hq']
    refine (mul_le_mul_of_nonneg_right hd hq'.le).trans ?_
    rw [mul_zero,add_zero]
    calc
      _ ≤ 2*Q^2*(2*(8*Q))*Q := by gcongr
      _ = 2*(16*Q^4) := by ring
      _ ≤ _ := by nlinarith [w.lo,le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) n) w.one]
  have he := w.tail hB hb hx
  rw [sub_div,div_right_comm (cut n B 0) (q : ℝ) (n : ℝ)] at hv
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,
    (abs_le.mp hy).1,(abs_le.mp hy).2,(abs_le.mp hv).1,(abs_le.mp hv).2]

theorem RangeBound.weighted (w : RangeBound n Q L) {y : ℝ}
    (hy : 0 ≤ y) (hu : y ≤ 1/Q) :
    |y*U n y| ≤ 5*(L/Q^2) := by
  obtain ⟨B,hB,hb,hb',hbn⟩ := w.cutoff
  have hq := w.qpos
  have hl := w.lpos
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy,hu.trans (one_div_le_one_div_of_le zero_lt_one w.ge |>.trans_eq (by norm_num))⟩
  have h₁ : |y*(U n y + cut n B y/n)| ≤ 3*(L/Q^2) := by
    rw [abs_mul,abs_of_nonneg hy]
    exact (mul_le_mul hu (w.tail hB hb hy') (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h₂ : |y*cut n B y/n| ≤ 2*(L/Q^2) := by
    rw [abs_div,abs_of_pos w.npos,div_le_iff₀ w.npos]
    refine (weighted_cut n B hy').trans ?_
    have hlog : 1+Real.log B ≤ L :=
      (add_le_add_right (Real.log_le_log (by exact_mod_cast hB) (by exact_mod_cast hbn)) _).trans w.log
    have hc : (B : ℝ) ≤ L*(n:ℝ)/Q^2 := by
      rw [le_div_iff₀ (by positivity)]
      refine (mul_le_mul_of_nonneg_right hb' (sq_nonneg Q)).trans ?_
      linarith [w.lo,le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) n) w.one,
        show 0 ≤ Q^4 by positivity]
    have hs : (n : ℝ)*y^2*(1+Real.log B) ≤ L*(n : ℝ)/Q^2 := by
      refine (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (n:ℝ)*y^2)).trans ?_
      refine le_trans (b := (n : ℝ)*(1/Q)^2*L) ?_ (by exact le_of_eq (by ring))
      gcongr
    exact (add_le_add hc hs).trans_eq (by ring)
  rw [mul_add,← mul_div_assoc y] at h₁
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]

end FareyFourthMoment
