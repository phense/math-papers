module

public import MersennePrimes.PrefixDecay
import Mathlib.Tactic

/-! One square sifting level for the main term and remainder of the pair sieve. -/

public section
noncomputable section
namespace MersennePrimes
open Real Filter Topology

theorem pair_square_level {y : ℝ} (hy : 1 ≤ y) :
    ∃ z : ℕ, 1 ≤ z ∧ (z:ℝ)^2 ≤ √y ∧ log y/8 ≤ log ((⌊√(z:ℝ)⌋₊:ℝ)+1) := by
  let v := y^(1/8:ℝ)
  let r := ⌊v⌋₊
  have hp := zero_lt_one.trans_le hy
  have hv : 1 ≤ v := Real.one_le_rpow hy (by norm_num)
  have hr : 1 ≤ r := Nat.le_floor (by simpa using hv)
  have hle : (r:ℝ) ≤ v := Nat.floor_le (zero_le_one.trans hv)
  refine ⟨r^2,one_le_pow₀ hr,?_,?_⟩
  · rw [Nat.cast_pow,← pow_mul]
    refine (pow_le_pow_left₀ (by positivity) hle _).trans_eq ?_
    unfold v
    rw [← Real.rpow_natCast,← Real.rpow_mul hp.le,Real.sqrt_eq_rpow]
    norm_num
  · rw [Nat.cast_pow,Real.sqrt_sq (by positivity),Nat.floor_natCast]
    have hh := Real.log_le_log (zero_lt_one.trans_le hv) (Nat.lt_floor_add_one v).le
    change log (y^(1/8:ℝ)) ≤ log ((r:ℝ)+1) at hh
    rw [Real.log_rpow hp] at hh
    linarith

theorem pair_scale_small :
    ∀ᶠ y : ℝ in atTop, 29*√y*(log y)^3 ≤ y/(log y)^2 := by
  filter_upwards [prefixDecay_pow (by norm_num : (0:ℝ) < 29) 5
    (by norm_num : (0:ℝ) < 1/2) 0,eventually_gt_atTop 1] with y hh hy
  have hp := zero_lt_one.trans hy
  have hl := log_pos hy
  rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.rpow_neg hp.le,
    ← Real.sqrt_eq_rpow,prefixDecay,neg_zero,zero_mul,exp_zero,← div_eq_mul_inv,
    div_le_iff₀ (Real.sqrt_pos.mpr hp),one_mul] at hh
  rw [le_div_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg y)
  rw [Real.mul_self_sqrt hp.le] at he
  linarith

theorem pair_scale_error :
    ∀ᶠ y : ℝ in atTop, ∀ z : ℕ, 1 ≤ z → (z:ℝ)^2 ≤ √y →
      2*z+(z:ℝ)^2*(1+log (2*(z:ℝ)))^3 ≤ y/(log y)^2 := by
  filter_upwards [pair_scale_small,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 2] with y hh hl hy z hz hz'
  have hz1 : (1:ℝ) ≤ z := by exact_mod_cast hz
  have hy0 : 0 < y := by linarith
  have h1 : (z:ℝ) ≤ √y := (show (z:ℝ) ≤ (z:ℝ)^2 by nlinarith).trans hz'
  have h2 : (z:ℝ) ≤ y := h1.trans (by nlinarith [Real.sq_sqrt hy0.le])
  have h3 := log_le_log (by positivity) (show 2*(z:ℝ) ≤ y^2 by nlinarith)
  rw [Real.log_pow] at h3
  push_cast at h3
  have hn := log_nonneg (show 1 ≤ 2*(z:ℝ) by linarith)
  have hl0 := zero_lt_one.trans_le hl
  have hu : 1+log (2*(z:ℝ)) ≤ 3*log y := by linarith
  have h4 : (z:ℝ)^2*(1+log (2*(z:ℝ)))^3 ≤ √y*(3*log y)^3 := by gcongr
  have h5 := mul_le_mul_of_nonneg_left (one_le_pow₀ hl (n := 3)) (Real.sqrt_nonneg y)
  linarith

end MersennePrimes
