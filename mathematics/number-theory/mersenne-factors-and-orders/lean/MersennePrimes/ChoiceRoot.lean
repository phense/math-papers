module

public import MersennePrimes.ChoiceMass
public import MersennePrimes.KummerScale
import Mathlib.Tactic

/-! A sieve level admitting every test while keeping the square of the level small. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

@[expose] def choiceRoot (X : ℝ) := X^(1/50:ℝ)

theorem choiceRoot_atTop : Tendsto choiceRoot atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/50)

theorem choiceRoot_error :
    ∀ᶠ X : ℝ in atTop, choiceRoot X ^ 20 ≤ X/(log X)^2 := by
  have hh := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 3/5 by norm_num)).bound
    zero_lt_one
  filter_upwards [hh,eventually_gt_atTop 1] with X he hx
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  rw [one_mul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    Real.rpow_two] at he
  rw [choiceRoot,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ (X^(1/50:ℝ))^20)).trans_eq ?_
  rw [← Real.rpow_mul_natCast hx0.le,← Real.rpow_add hx0]
  norm_num

theorem choiceRoot_product (hh : PrimeHarmonicEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∏ p ∈ Nat.primesLE ⌊choiceRoot X⌋₊, (1-1/(p:ℝ)) ≤ C/log X := by
  obtain ⟨C,hC,h⟩ := primeHarmonic_product hh
  refine ⟨50*C,by positivity,?_⟩
  filter_upwards [choiceRoot_atTop.eventually h,eventually_gt_atTop 1] with X he hx
  refine he.trans_eq ?_
  rw [choiceRoot,Real.log_rpow (zero_lt_one.trans hx)]
  ring

theorem choiceRoot_tests :
    ∀ᶠ X : ℝ in atTop, 2 ≤ choiceRoot X ∧ choiceRoot X ≤ X := by
  filter_upwards [choiceRoot_atTop.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 1] with X h hx
  refine ⟨h,?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1:ℝ)/50 ≤ 1)).trans_eq
    (Real.rpow_one X)

end MersennePrimes
