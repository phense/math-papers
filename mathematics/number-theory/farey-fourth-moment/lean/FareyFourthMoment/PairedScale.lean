-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Primitive
public import FareyFourthMoment.Increments
public import FareyFourthMoment.Head
import Mathlib.Tactic

/-!
# The two scales in the paired estimate

The main estimates are finite. The constant L controls Mertens sums only
up to the order in use, and the elementary harmonic loss.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open PaperLib.ArithmeticFunction

structure RangeBound (n : ℕ) (Q L : ℝ) : Prop where
  ge : 1 ≤ Q
  lo : 16*Q^4 ≤ n
  hi : (n : ℝ) ≤ 32*Q^4
  one : 1 ≤ L
  log : 1 + Real.log n ≤ L
  mob : ∀ m : ℕ, m ≤ n → |mertens (m : ℝ)| ≤ L * (m : ℝ)^(1/2 : ℝ)

def spanT (Q : ℝ) := 4*Q^3

variable {n : ℕ} {Q L : ℝ}

theorem RangeBound.qpos (w : RangeBound n Q L) : 0 < Q := by linarith [w.ge]
theorem RangeBound.lpos (w : RangeBound n Q L) : 0 < L := by linarith [w.one]
theorem RangeBound.npos (w : RangeBound n Q L) : (0 : ℝ) < n := by
  have := w.qpos
  exact lt_of_lt_of_le (by positivity) w.lo

theorem RangeBound.order (w : RangeBound n Q L) : 1 ≤ n := by
  have h : 0 < n := by exact_mod_cast w.npos
  exact h

theorem RangeBound.sq (w : RangeBound n Q L) : 2*Q^2 ≤ n := by
  have h : Q^2 ≤ Q^4 := pow_le_pow_right₀ w.ge (by decide)
  linarith [w.lo,sq_nonneg Q]

theorem RangeBound.frame (w : RangeBound n Q L) : Frame n (spanT Q) := by
  have hp := w.qpos
  have hs : Q^3 ≤ Q^4 := pow_le_pow_right₀ w.ge (by decide)
  exact ⟨w.order, by unfold spanT; positivity, by unfold spanT; linarith [w.lo, pow_nonneg hp.le 3]⟩

theorem RangeBound.qt (w : RangeBound n Q L) : Q ≤ spanT Q := by
  have := w.qpos
  unfold spanT
  linarith [le_self_pow₀ w.ge (by decide : (3:ℕ) ≠ 0)]

theorem RangeBound.den (w : RangeBound n Q L) : Frame n Q :=
  ⟨w.order,w.qpos,w.qt.trans w.frame.le⟩

theorem RangeBound.width (w : RangeBound n Q L) : spanT Q / n ≤ 1 / Q := by
  rw [spanT,div_le_div_iff₀ w.npos w.qpos]
  nlinarith [w.lo,show (0 : ℝ) ≤ Q^4 by positivity]

theorem RangeBound.denom (w : RangeBound n Q L) : (n : ℝ) / spanT Q ≤ 8*Q := by
  rw [div_le_iff₀ w.frame.hp,spanT]
  linarith [w.hi]

theorem RangeBound.tiny (w : RangeBound n Q L) : 1 / (n : ℝ) ≤ L / Q^2 := by
  have hq := w.qpos
  rw [div_le_div_iff₀ w.npos (by positivity),one_mul]
  exact (show Q^2 ≤ n by linarith [w.sq,sq_nonneg Q]).trans
    (le_mul_of_one_le_left (by positivity) w.one)

theorem RangeBound.dim (w : RangeBound n Q L) : L / Q^2 ≤ L/Q := by
  have := w.lpos
  exact div_le_div_of_nonneg_left (by positivity) w.qpos (by nlinarith [w.ge])

theorem RangeBound.uniform (w : RangeBound n Q L) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |U n x| ≤ 4*L := by
  have hm : ∀ m : ℕ, m ≤ n → |mertens (m : ℝ)| ≤ L*(m : ℝ)^(1-1/2 : ℝ) := by
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
    exact w.mob
  have he := power_tail_upto (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
    w.lpos.le hm w.order (le_refl 1) hx
  simp [cut] at he
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast w.order
  have hs := rotation_abs n x
  rw [U,abs_div,abs_of_pos w.npos,div_le_iff₀ w.npos,abs_le]
  constructor <;> nlinarith [w.one,(abs_le.mp he).1,(abs_le.mp he).2,
    (abs_le.mp hs).1,(abs_le.mp hs).2]

theorem RangeBound.cutoff (w : RangeBound n Q L) :
    ∃ B : ℕ, 1 ≤ B ∧ Q^2 ≤ B ∧ (B : ℝ) ≤ 2*Q^2 ∧ B ≤ n := by
  let B := ⌈Q^2⌉₊
  have hb : Q^2 ≤ B := Nat.le_ceil _
  have hs : 1 ≤ Q^2 := one_le_pow₀ w.ge
  have hu : (B : ℝ) ≤ 2*Q^2 := by
    linarith [show (B : ℝ) < Q^2+1 from Nat.ceil_lt_add_one (sq_nonneg Q)]
  exact ⟨B,by exact_mod_cast hs.trans hb,hb,hu,by exact_mod_cast hu.trans w.sq⟩

theorem RangeBound.tail (w : RangeBound n Q L) {B : ℕ} (hB : 1 ≤ B) (hb : Q^2 ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |U n x + cut n B x / n| ≤ 3*(L/Q) := by
  have hm : ∀ m : ℕ, m ≤ n → |mertens (m : ℝ)| ≤ L*(m : ℝ)^(1-1/2 : ℝ) := by
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
    exact w.mob
  have he := power_tail_upto (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
    w.lpos.le hm w.order hB hx
  have hq := w.qpos
  have hl := w.lpos
  have hs : (B : ℝ)^(-(1/2 : ℝ)) ≤ 1/Q := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← one_div]
    exact one_div_le_one_div_of_le hq (Real.le_sqrt_of_sq_le hb)
  have hc : |U n x + cut n B x/n + 1/(n:ℝ)/2| ≤ 2*(L/Q) := by
    rw [show U n x + cut n B x/n + 1/(n:ℝ)/2 =
      (Rat.fareyDiscrepancy n x+1/2+cut n B x)/n by unfold U; ring,
      abs_div,abs_of_pos w.npos, div_le_iff₀ w.npos]
    refine he.trans ?_
    exact (mul_le_mul_of_nonneg_left hs (by positivity :
      0 ≤ L/(1/2)*(n : ℝ))).trans_eq (by ring)
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hc).1,(abs_le.mp hc).2,w.tiny.trans w.dim,
    show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]

end FareyFourthMoment
