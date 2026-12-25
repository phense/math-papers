module

public import MersennePrimes.JointDepth
public import MersennePrimes.JointTotient
import Mathlib.Tactic

/-! Uniformity when replacing the exponent scale x by the factor scale mx + 1. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

@[expose] def jointShift (m : ℕ) (x : ℝ) := (m:ℝ)*x+1

theorem jointShift_range {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 2 ≤ x) :
    x ≤ jointShift m x ∧ jointShift m x ≤ 2*m*x := by
  have hm₁ : (1:ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hx₀ : 0 < x := by linarith
  have hh := le_mul_of_one_le_left hx₀.le hm₁
  unfold jointShift
  constructor <;> linarith

theorem jointShift_depth {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 2 ≤ x)
    (hz : (m:ℝ) ≤ jointDepth x) :
    (m:ℝ) ≤ jointDepth (jointShift m x) ∧ jointDepth (jointShift m x) ≤ x := by
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ := zero_lt_one.trans_le hx₁
  have hu : (m:ℝ) ≤ x := hz.trans (rpow_le_self_of_one_le hx₁
    (by norm_num [jointSlice,jointLoss]))
  obtain ⟨hl,hh⟩ := jointShift_range hm hx
  refine ⟨hz.trans (rpow_le_rpow hx₀.le hl jointSlice_range.1.le),?_⟩
  have hv : jointShift m x ≤ x^3 := by
    refine hh.trans ?_
    rw [pow_succ,sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hx hu (Nat.cast_nonneg _) hx₀.le) hx₀.le
  refine (rpow_le_rpow (hx₀.le.trans hl) hv jointSlice_range.1.le).trans ?_
  rw [← Real.rpow_natCast_mul hx₀.le]
  exact rpow_le_self_of_one_le hx₁ (by norm_num [jointSlice,jointLoss])

theorem jointShift_weight {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 2 ≤ x) {L : ℝ}
    (hL : 0 < L) :
    L*(jointShift m x/(log (jointShift m x))^2)*((jointRatio m)^2/(m:ℝ)^2) ≤
      2*L*(x/(log x)^2)*((jointRatio m)^2/m) := by
  have hx₁ : 1 < x := by linarith
  have hx₀ := zero_lt_one.trans hx₁
  have hl := log_pos hx₁
  obtain ⟨ha,hb⟩ := jointShift_range hm hx
  have hs : jointShift m x/(log (jointShift m x))^2 ≤ 2*m*x/(log x)^2 :=
    (div_le_div_of_nonneg_right hb (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hl.le (log_le_log hx₀ ha) _))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hL.le)
    (by positivity : 0 ≤ (jointRatio m)^2/(m:ℝ)^2)).trans_eq ?_
  field_simp

end MersennePrimes
