module

public import MersennePrimes.JointScale
public import MersennePrimes.ChoiceRoot
import Mathlib.Tactic

/-! A fixed power of x that absorbs the combined cost of all sieve errors. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

@[expose] def jointSlice : ℝ := jointLoss/32

@[expose] def jointDepth (x : ℝ) := x^jointSlice

theorem jointSlice_range : 0 < jointSlice ∧ jointSlice < 1/50 := by
  norm_num [jointSlice,jointLoss]

theorem jointDepth_atTop : Tendsto jointDepth atTop atTop :=
  tendsto_rpow_atTop jointSlice_range.1

theorem jointDepth_range {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ jointDepth x ∧ jointDepth x ≤ x^(1/50:ℝ) ∧ (jointDepth x)^11 ≤ √(3*x) := by
  have hx₀ := zero_lt_one.trans_le hx
  refine ⟨one_le_rpow hx jointSlice_range.1.le,
    rpow_le_rpow_of_exponent_le hx jointSlice_range.2.le,?_⟩
  apply le_trans _ (sqrt_le_sqrt (by linarith : x ≤ 3*x))
  rw [jointDepth,← Real.rpow_mul_natCast hx₀.le,sqrt_eq_rpow]
  exact rpow_le_rpow_of_exponent_le hx (by norm_num [jointSlice,jointLoss])

theorem jointDepth_error :
    ∀ᶠ x : ℝ in atTop, x^(1-jointLoss)*(jointDepth x)^24 ≤ x/(log x)^2 := by
  have hh := (isLittleO_log_rpow_rpow_atTop 2 (show 0 < jointLoss/4 by
    norm_num [jointLoss])).bound zero_lt_one
  filter_upwards [hh,eventually_gt_atTop 1] with x he hx
  have hx₀ := zero_lt_one.trans hx
  have hl := log_pos hx
  rw [one_mul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    Real.rpow_two] at he
  rw [jointDepth,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ x^(1-jointLoss)*(x^jointSlice)^24)).trans_eq ?_
  rw [← Real.rpow_mul_natCast hx₀.le,← Real.rpow_add hx₀,← Real.rpow_add hx₀]
  norm_num [jointSlice,jointLoss]

theorem jointDepth_product (hh : PrimeHarmonicEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∏ p ∈ Nat.primesLE ⌊jointDepth x⌋₊, (1-1/(p:ℝ)) ≤ C/log x := by
  obtain ⟨C,hC,h⟩ := primeHarmonic_product hh
  refine ⟨C/jointSlice,div_pos hC jointSlice_range.1,?_⟩
  filter_upwards [jointDepth_atTop.eventually h,eventually_gt_atTop 1] with x he hx
  refine he.trans_eq ?_
  rw [jointDepth,Real.log_rpow (zero_lt_one.trans hx),div_div]

end MersennePrimes
