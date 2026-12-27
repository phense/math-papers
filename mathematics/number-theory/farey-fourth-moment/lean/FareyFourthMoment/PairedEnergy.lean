-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Partners
import Mathlib.Tactic

/-!
# A first-order cancellation for the sum of two squares
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Set

variable {n : ℕ} {Q L t : ℝ} {i : Index}

theorem RangeBound.base_abs (w : RangeBound n Q L) (hi : i ∈ windowsAt Q)
    (ht : t ∈ Icc (0 : ℝ) (spanT Q)) : |baseHeight n i t| ≤ 4*L := by
  have hq : (1 : ℝ) ≤ i.1 := by exact_mod_cast (w.den.mem_windows.mp hi).1
  rw [baseHeight,abs_div,Nat.abs_cast]
  exact (div_le_self (abs_nonneg _) hq).trans (w.uniform (w.time ht).1)

theorem RangeBound.base_weight (w : RangeBound n Q L) (hi : i ∈ windowsAt Q)
    (ht : t ∈ Icc (0 : ℝ) (spanT Q)) : t/n*|baseHeight n i t| ≤ 5*(L/Q^2) := by
  have hq : (1 : ℝ) ≤ i.1 := by exact_mod_cast (w.den.mem_windows.mp hi).1
  obtain ⟨hy,hu⟩ := w.time ht
  have he := w.weighted hy.1 hu
  rw [abs_mul,abs_of_nonneg hy.1] at he
  rw [baseHeight,abs_div,Nat.abs_cast]
  exact (mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) hq) hy.1).trans he

theorem RangeBound.cross (w : RangeBound n Q L) (hi : i ∈ windowsAt Q)
    (ht : t ∈ Icc (0 : ℝ) (spanT Q)) :
    |baseHeight n i t * (orient n i t + orient n (mate i) t - 2*baseHeight n i t)| ≤
      22*(L/Q)^2 := by
  have h₁ := w.increment hi ht
  have h₂ := w.increment (w.partner hi).1 ht
  have hh : baseHeight n (mate i) t = baseHeight n i t := by simp [baseHeight,mate_denom]
  rw [hh] at h₂
  have ho := w.offsets hi
  have h₃ : |orient n i t + orient n (mate i) t - 2*baseHeight n i t| ≤
      2*(t/n)*L + 3*(1/n) := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
      (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp ho).1,(abs_le.mp ho).2]
  have h₄ := mul_le_mul (w.base_abs hi ht) w.tiny (by positivity) (mul_nonneg (by norm_num) w.lpos.le)
  have h₅ := mul_le_mul_of_nonneg_right (w.base_weight hi ht) w.lpos.le
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)).trans ?_
  calc
    _ = 2*(t/n*|baseHeight n i t| * L) + 3*(|baseHeight n i t| * (1/n)) := by ring
    _ ≤ 2*(5*(L/Q^2)*L) + 3*(4*L*(L/Q^2)) := by gcongr
    _ = _ := by ring

/-- The first-order contribution of the rational center cancels in this sum. -/
theorem RangeBound.sum_squares (w : RangeBound n Q L) (hi : i ∈ windowsAt Q)
    (ht : t ∈ Icc (0 : ℝ) (spanT Q)) :
    |U n (point n i t)^2 + U n (point n (mate i) t)^2 - 2*(baseHeight n i t)^2| ≤
      244*(L/Q)^2 := by
  have h₁ := w.deviation hi ht
  have h₂ := w.deviation (w.partner hi).1 ht
  rw [show baseHeight n (mate i) t = baseHeight n i t by simp [baseHeight,mate_denom]] at h₂
  have hu := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have hv := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at hu hv
  have hc := w.cross hi ht
  rw [← orient_sq,← orient_sq,abs_le]
  constructor <;> linarith [(abs_le.mp hc).1,(abs_le.mp hc).2,
    sq_nonneg (orient n i t - baseHeight n i t),
    sq_nonneg (orient n (mate i) t - baseHeight n i t),sq_nonneg (L/Q)]

theorem RangeBound.test_weight (w : RangeBound n Q L) (hi : i ∈ windowsAt Q)
    (ht : t ∈ Icc (0 : ℝ) (spanT Q)) :
    dist (point n i t) (center i) * U n (point n i t)^2 ≤ 60*(L/Q)^2 := by
  have hq : (1 : ℝ) ≤ i.1 := by exact_mod_cast (w.den.mem_windows.mp hi).1
  have hy := (w.time ht).1.1
  have ht0 := ht.1
  have hq' := w.qpos
  have hl := w.lpos
  have hd : dist (point n i t) (center i) ≤ t/n := by
    have hc : t / (i.1*(n:ℝ)) ≤ t/n := by
      rw [mul_comm (i.1 : ℝ),← div_div]
      exact div_le_self hy hq
    rw [Real.dist_eq,point]
    split <;> rw [abs_le] <;> constructor <;>
      linarith [show 0 ≤ t/(i.1*(n:ℝ)) by positivity]
  have he : |U n (point n i t)| ≤ |baseHeight n i t| + 10*(L/Q) := by
    have hh := w.deviation hi ht
    have hr : |U n (point n i t)| = |orient n i t| := by unfold orient; split <;> simp
    rw [hr]
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,
      le_abs_self (baseHeight n i t),neg_le_abs (baseHeight n i t)]
  have hc : dist (point n i t) (center i) * |U n (point n i t)| ≤ 15*(L/Q^2) := by
    refine (mul_le_mul hd he (abs_nonneg _) hy).trans ?_
    rw [mul_add]
    refine (add_le_add (w.base_weight hi ht)
      (mul_le_mul_of_nonneg_right (w.time ht).2 (by positivity : 0 ≤ 10*(L/Q)))).trans_eq ?_
    ring
  rw [← sq_abs,pow_two,← mul_assoc]
  exact (mul_le_mul hc (w.uniform (w.frame.point_unit (w.lift_index hi) ht))
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem RangeBound.spread (w : RangeBound n Q L) (hi : i ∈ windowsAt Q)
    (ht : t ∈ Icc (0 : ℝ) (spanT Q)) :
    (U n (point n i t)^2 - U n (point n (mate i) t)^2)^2 ≤
      800*(L/Q)^2*(U n (point n i t)^2 + U n (point n (mate i) t)^2) := by
  have h₁ := w.deviation hi ht
  have h₂ := w.deviation (w.partner hi).1 ht
  rw [show baseHeight n (mate i) t = baseHeight n i t by simp [baseHeight,mate_denom]] at h₂
  have hd : |orient n i t - orient n (mate i) t| ≤ 20*(L/Q) := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
      (abs_le.mp h₂).1,(abs_le.mp h₂).2]
  have hv := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hv
  rw [← orient_sq,← orient_sq,sq_sub_sq,mul_pow]
  have hs : (orient n i t + orient n (mate i) t)^2 ≤
      2*(orient n i t^2+orient n (mate i) t^2) := by
    nlinarith [sq_nonneg (orient n i t - orient n (mate i) t)]
  exact (mul_le_mul hs hv (sq_nonneg _) (by positivity)).trans_eq (by ring)

theorem double_base_square (w : RangeBound n Q L) (v : RangeBound (2*n) Q L)
    (hi : i ∈ windowsAt Q) (ht : t ∈ Icc (0 : ℝ) (spanT Q)) :
    |baseHeight (2*n) i t ^ 2 - baseHeight n i t ^ 2| ≤ 10*(L/Q)^2 := by
  have hp : (1 : ℝ) ≤ i.1 := by exact_mod_cast (w.den.mem_windows.mp hi).1
  have he : t / (↑(2*n : ℕ) : ℝ) = t / n / 2 := by push_cast; ring
  have hv := (v.time ht).1.1
  have hh : |baseHeight (2*n) i t - baseHeight n i t| ≤ (t/(↑(2*n : ℕ) : ℝ))*L := by
    rw [baseHeight,baseHeight,← sub_div,abs_div,Nat.abs_cast,he]
    rw [he] at hv
    exact (div_le_self (abs_nonneg _) hp).trans
      ((double_zero w.order (w.time ht).1).trans (mul_le_mul_of_nonneg_left v.log hv))
  have hs : (t/(↑(2*n : ℕ) : ℝ)) * |baseHeight n i t| ≤ 5*(L/Q^2) := by
    exact (mul_le_mul_of_nonneg_right (show t/(↑(2*n : ℕ) : ℝ) ≤ t/n by
      rw [he]; linarith [(w.time ht).1.1]) (abs_nonneg _)).trans (w.base_weight hi ht)
  rw [sq_sub_sq,abs_mul]
  refine (mul_le_mul (abs_add_le _ _) hh (abs_nonneg _) (by positivity)).trans ?_
  have h₀ := mul_le_mul_of_nonneg_right (add_le_add (v.base_weight hi ht) hs) w.lpos.le
  refine le_trans (le_of_eq ?_) (h₀.trans_eq (by ring))
  ring

end FareyFourthMoment
