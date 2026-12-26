module

public import MersennePrimes.PrimitiveOnly
import Mathlib.Tactic

/-! Two uniform comparisons for the size of a dyadic prime divisor. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem primitive_threshold {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ b : ℕ, X^η < b → 2*X+1 < (2:ℝ)^b := by
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  have he := (isLittleO_log_rpow_atTop hη).bound (half_pos hp)
  filter_upwards [he,eventually_ge_atTop (3:ℝ)] with X hh hx b hb
  have hx0 : 0 < X := by linarith
  have hl := log_pos (show 1 < X by linarith)
  rw [Real.norm_of_nonneg hl.le,Real.norm_of_nonneg (by positivity)] at hh
  refine lt_of_le_of_lt (by nlinarith : 2*X+1 ≤ X^2) ?_
  rw [← log_lt_log_iff (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith [mul_lt_mul_of_pos_right hb hp]

theorem primitive_power {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/4) :
    ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, X^(1/2+δ) < n → 2*X < (n:ℝ)^(2-δ) := by
  filter_upwards [(tendsto_rpow_atTop hd).eventually (eventually_gt_atTop 2),
    eventually_gt_atTop 1] with X he hx n hn
  have hx0 := zero_lt_one.trans hx
  calc
    _ < X^δ*X := mul_lt_mul_of_pos_right he hx0
    _ = X^(δ+1) := by rw [Real.rpow_add hx0,Real.rpow_one]
    _ ≤ X^((1/2+δ)*(2-δ)) :=
      Real.rpow_le_rpow_of_exponent_le hx.le (by nlinarith)
    _ ≤ _ := by
      rw [Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow (by positivity) hn.le (by linarith)

end MersennePrimes
