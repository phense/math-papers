module

public import MersennePrimes.AuriTriple
public import MersennePrimes.AuriLarge
import Mathlib.Tactic

/-! Choose one binary modulus and bound the number of exceptional powers. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

@[expose] def fiveBits (η X : ℝ) := ⌊X^η/2⌋₊

@[expose] def fiveCap (η X : ℝ) := ⌊X/X^η⌋₊+2

theorem five_bits_large {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, 3 ≤ fiveBits η X ∧
      2*(fiveBits η X:ℝ) ≤ X^η ∧ 8*(X+2) < (2:ℝ)^(fiveBits η X) := by
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  have he := (isLittleO_log_rpow_atTop hη).bound (by positivity : 0 < log 2/8)
  filter_upwards [he,eventually_ge_atTop (16:ℝ),(tendsto_rpow_atTop hη).eventually
    (eventually_ge_atTop 8)] with X hh hx hz
  have hx0 : 0 < X := by linarith
  have hl := log_pos (show 1 < X by linarith)
  rw [Real.norm_of_nonneg hl.le,Real.norm_of_nonneg (by positivity)] at hh
  unfold fiveBits
  refine ⟨Nat.le_floor (by push_cast; linarith),?_,?_⟩
  · linarith [Nat.floor_le (by positivity : 0 ≤ X^η/2)]
  have he : X^η/4 < (⌊X^η/2⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (X^η/2)]
  refine lt_of_le_of_lt (by nlinarith : 8*(X+2) ≤ X^2) ?_
  rw [← log_lt_log_iff (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith [mul_lt_mul_of_pos_right he hp]

theorem five_cap_small {η c : ℝ} (hη : 0 < η) (hu : η ≤ 1) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, (fiveCap η X:ℝ) ≤ c*(X/(log X)^2) := by
  have hh := (isLittleO_log_rpow_rpow_atTop 2 hη).bound (by positivity : 0 < c/3)
  filter_upwards [hh,eventually_gt_atTop 1] with X he hx
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    Real.rpow_two] at he
  have hu' := (one_le_div (by positivity : 0 < X^η)).mpr (rpow_le_self_of_one_le hx.le hu)
  unfold fiveCap
  push_cast
  calc
    _ ≤ 3*(X/X^η) := by linarith [Nat.floor_le (by positivity : 0 ≤ X/X^η)]
    _ ≤ _ := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right he hx0.le]

end MersennePrimes
