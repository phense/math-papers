module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Uniform normalization of the two error terms in the prime sum. -/

public section
noncomputable section
namespace MersennePrimes
open Real

@[expose] def jointLoss : ℝ := 1 / 10^6

theorem jointLog_scale {x : ℝ} (hx : 2 ≤ x) :
    √(3*x) * log (3*x) ≤ 12*x^(1-jointLoss) := by
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have ht : 0 < 3*x := by positivity
  calc
    _ ≤ √(3*x) * ((3*x)^(1/4:ℝ)/(1/4:ℝ)) :=
      mul_le_mul_of_nonneg_left (log_le_rpow_div ht.le (by norm_num)) (sqrt_nonneg _)
    _ = 4*(3*x)^(3/4:ℝ) := by
      rw [sqrt_eq_rpow,show (3/4:ℝ) = 1/2+1/4 by norm_num,rpow_add ht]
      ring
    _ = 4*(3:ℝ)^(3/4:ℝ)*x^(3/4:ℝ) := by rw [Real.mul_rpow (by norm_num) hx₀.le,mul_assoc]
    _ ≤ 4*3*x^(1-jointLoss) := by
      have hh : (3:ℝ)^(3/4:ℝ) ≤ (3:ℝ) :=
        Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
      exact mul_le_mul (by gcongr)
        (Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num [jointLoss])) (by positivity)
        (by norm_num)
    _ = _ := by norm_num

theorem jointScale_normalize {x D F C U I S M : ℝ} (hx : 2 ≤ x) (hD : 1 ≤ D)
    (hF : 0 ≤ F) (hC : 0 < C) (hU : U ≤ 4*D^2)
    (hI : |I-x*M| ≤ C*x^(1-jointLoss)*U)
    (hS : |I-D*S| ≤ √(3*x)*(D*(log (3*x)*F))) :
    |S - x*M/D| ≤ (12*F+4*C)*x^(1-jointLoss)*D := by
  have hp := zero_lt_one.trans_le hD
  have hx₀ : 0 < x := by linarith
  have he : |D*(S-x*M/D)| = D*|S-x*M/D| := by rw [abs_mul,abs_of_pos hp]
  rw [← mul_le_mul_iff_right₀ hp,← he,mul_sub,mul_div_cancel₀ _ hp.ne']
  refine (abs_sub_le (D*S) I (x*M)).trans ?_
  rw [abs_sub_comm (D*S)]
  refine (add_le_add hS hI).trans ?_
  calc
    _ = √(3*x)*log (3*x)*(D*F) + C*x^(1-jointLoss)*U := by ring
    _ ≤ 12*x^(1-jointLoss)*(D^2*F) + C*x^(1-jointLoss)*(4*D^2) := by
      exact add_le_add (mul_le_mul (jointLog_scale hx)
        (mul_le_mul_of_nonneg_right (by nlinarith : D ≤ D^2) hF) (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left hU (by positivity))
    _ = _ := by ring

end MersennePrimes
