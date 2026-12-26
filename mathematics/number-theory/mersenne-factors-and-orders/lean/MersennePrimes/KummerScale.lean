module

public import MersennePrimes.KummerInputs
import Mathlib.Tactic

/-! Elementary size estimates for the expanding range of tests. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem testLimit_pos (a X : ℝ) : 0 < testLimit a X := exp_pos _

theorem testLimit_atTop {a : ℝ} (ha : 0 < a) : Tendsto (testLimit a) atTop atTop :=
  tendsto_exp_atTop.comp ((tendsto_rpow_atTop ha).comp tendsto_log_atTop)

theorem testLimit_mono {a b X : ℝ} (hab : a ≤ b) (hx : 1 ≤ log X) :
    testLimit a X ≤ testLimit b X :=
  exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hx hab)

theorem testLimit_subpower {a c : ℝ} (ha : a < 1) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, testLimit a X ≤ X^c := by
  have ht := tendsto_rpow_neg_atTop (sub_pos.mpr ha)
  rw [neg_sub] at ht
  filter_upwards [tendsto_log_atTop.eventually (ht.eventually (gt_mem_nhds hc)),
    eventually_gt_atTop 1] with X he hx
  have hl := log_pos hx
  rw [Real.rpow_sub hl,Real.rpow_one,div_lt_iff₀ hl] at he
  rw [testLimit,Real.rpow_def_of_pos (zero_lt_one.trans hx),exp_le_exp]
  linarith

theorem testLimit_floor {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℝ in atTop, log X ≤ (⌊testLimit a X⌋₊:ℝ) := by
  have hh := (isLittleO_log_rpow_atTop ha).bound (show 0 < (1:ℝ)/2 by norm_num)
  filter_upwards [tendsto_log_atTop.eventually hh,tendsto_log_atTop.eventually
    (eventually_ge_atTop 2)] with X he hx
  have hx1 : 1 ≤ log X := by linarith
  have hx0 : 0 < log X := by linarith
  rw [Real.norm_of_nonneg (log_nonneg hx1),Real.norm_of_nonneg (by positivity)] at he
  have hu : (log X)^2 ≤ testLimit a X := by
    rw [testLimit,← log_le_iff_le_exp (by positivity),Real.log_pow]
    push_cast
    linarith
  nlinarith [Nat.lt_floor_add_one (testLimit a X)]

theorem testLimit_remainder {u : ℝ} (hu : u < 1) :
    ∀ᶠ X : ℝ in atTop, testLimit u X * X^(1-(1/1000000:ℝ)) ≤ X/(log X)^2 := by
  have hh := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1/2000000 by norm_num)).bound
    zero_lt_one
  filter_upwards [testLimit_subpower (c := 1/2000000) hu (by norm_num),
    hh,eventually_gt_atTop 1] with X ht he hx
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  rw [one_mul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    Real.rpow_two] at he
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ X^(1/2000000:ℝ)*X^(1-(1/1000000:ℝ))*X^(1/2000000:ℝ) := by gcongr
    _ = _ := by
      rw [← Real.rpow_add hx0,← Real.rpow_add hx0]
      norm_num

end MersennePrimes
