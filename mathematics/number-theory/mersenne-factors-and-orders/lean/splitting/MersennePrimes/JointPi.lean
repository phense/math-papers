module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-! A common real endpoint lower bound for the prime count on both compilers. -/

public section
noncomputable section
namespace MersennePrimes
open Real

theorem jointPi_lower {x : ℝ} (hx : 32 ≤ x) :
    x/log x ≤ 4*(⌊x⌋₊.primeCounting:ℝ) := by
  have hx₁ : 1 < x := by linarith
  have hx₀ := zero_lt_one.trans hx₁
  have hl := log_pos hx₁
  have hu := log_le_sub_one_of_pos (by positivity : 0 < (x+2)/8)
  rw [log_div (by positivity) (by norm_num)] at hu
  have h₈ : log 8 = 3*log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    norm_num
  have h₂ : (1:ℝ)/2 ≤ log 2 := by
    have := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
    rw [one_div,log_inv] at this
    norm_num at this
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Chebyshev.pi_ge' hx₁) (by norm_num : (0:ℝ) ≤ 4))
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hl.le
  nlinarith [mul_nonneg (show 0 ≤ x-4 by linarith) (sub_nonneg.mpr h₂)]

end MersennePrimes
