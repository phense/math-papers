-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.PairedEnergy
import Mathlib.Tactic

/-!
# From paired square estimates to tested fourth powers
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Set

def both (n : ℕ) (i : Index) (t : ℝ) (f : ℝ → ℝ) :=
  f (point n i t) + f (point n (mate i) t)

def density (n : ℕ) (g : ℝ → ℝ) (x : ℝ) := g x * U n x ^ 4
def doubleEnergy (n : ℕ) (i : Index) (t : ℝ) := both n i t (fun x ↦ U n x^2)

theorem doubleEnergy_nonneg (n : ℕ) (i : Index) (t : ℝ) :
    0 ≤ doubleEnergy n i t := add_nonneg (sq_nonneg _) (sq_nonneg _)

variable {n : ℕ} {Q L t : ℝ} {i : Index} {g : ℝ → ℝ}

theorem RangeBound.freeze_one (w : RangeBound n Q L) (hg : UnitTest g) (hi : i ∈ windowsAt Q)
    (ht : t ∈ Icc (0 : ℝ) (spanT Q)) :
    |density n g (point n i t) - g (center i) * U n (point n i t)^4| ≤
      60*(L/Q)^2 * U n (point n i t)^2 := by
  have hd := hg.variation _ (w.frame.point_unit (w.lift_index hi) ht) _ (w.den.center_unit hi)
  rw [density,← sub_mul,abs_mul,abs_pow,show (4:ℕ) = 2+2 by decide,pow_add,
    sq_abs,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans (w.test_weight hi ht)) (sq_nonneg _)

theorem RangeBound.fourth_pair (w : RangeBound n Q L) (hg : UnitTest g) (hi : i ∈ windowsAt Q)
    (ht : t ∈ Icc (0 : ℝ) (spanT Q)) :
    |both n i t (density n g) - g (center i) * (doubleEnergy n i t)^2 / 2| ≤
      460*(L/Q)^2 * doubleEnergy n i t := by
  have h₁ := w.freeze_one hg hi ht
  have h₂ := w.freeze_one hg (w.partner hi).1 ht
  rw [mate_center (w.den.mem_windows.mp hi).2.2.1] at h₂
  have hs := w.spread hi ht
  have h₃ : |g (center i) * (U n (point n i t)^2 - U n (point n (mate i) t)^2)^2| ≤
      800*(L/Q)^2*doubleEnergy n i t := by
    rw [abs_mul,abs_pow,sq_abs]
    exact (mul_le_of_le_one_left (sq_nonneg _) (hg.size _ (w.den.center_unit hi))).trans hs
  unfold doubleEnergy both at h₃ ⊢
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

theorem paired_test (w : RangeBound n Q L) (v : RangeBound (2*n) Q L)
    (hg : UnitTest g) (hi : i ∈ windowsAt Q) (ht : t ∈ Icc (0 : ℝ) (spanT Q)) :
    |both (2*n) i t (density (2*n) g) - both n i t (density n g)| ≤
      714*(L/Q)^2*(doubleEnergy (2*n) i t + doubleEnergy n i t) := by
  have hd : |doubleEnergy (2*n) i t - doubleEnergy n i t| ≤ 508*(L/Q)^2 := by
    have h₁ := w.sum_squares hi ht
    have h₂ := v.sum_squares hi ht
    have h₃ := double_base_square w v hi ht
    unfold doubleEnergy both
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
      (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]
  have hp := doubleEnergy_nonneg n i t
  have hp' := doubleEnergy_nonneg (2*n) i t
  have he : |g (center i)*(doubleEnergy (2*n) i t^2 - doubleEnergy n i t^2)| ≤
      508*(L/Q)^2*(doubleEnergy (2*n) i t + doubleEnergy n i t) := by
    rw [abs_mul,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hp' hp)]
    exact (mul_le_of_le_one_left (by positivity) (hg.size _ (w.den.center_unit hi))).trans
      ((mul_le_mul_of_nonneg_left hd (add_nonneg hp' hp)).trans_eq (mul_comm _ _))
  have h₁ := w.fourth_pair hg hi ht
  have h₂ := v.fourth_pair hg hi ht
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp he).1,(abs_le.mp he).2]

end FareyFourthMoment
