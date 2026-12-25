module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! A common error scale for iterating prime extensions of binary prefixes. -/

public section
noncomputable section
namespace MersennePrimes
open Real Filter Topology

@[expose] def prefixDecay (t x : ℝ) := exp (-t*(log (log x))^3)

theorem prefixDecay_pos (t x : ℝ) : 0 < prefixDecay t x := exp_pos _

theorem prefixDecay_mul (s t x : ℝ) :
    prefixDecay s x * prefixDecay t x = prefixDecay (s+t) x := by
  unfold prefixDecay
  rw [← exp_add]
  congr 1
  ring

theorem prefixDecay_absorb {C : ℝ} (hC : 0 < C) (B : ℝ) {s t : ℝ} (hst : s < t) :
    ∀ᶠ x : ℝ in atTop, C * (log x)^B * prefixDecay t x ≤ prefixDecay s x := by
  let D := |B|+|log C|
  have hg := tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [hg.eventually (eventually_ge_atTop (D/(t-s))),
    hg.eventually (eventually_ge_atTop 1),eventually_gt_atTop 1] with x hx hx' hx''
  simp only [Function.comp_apply] at hx hx'
  rw [div_le_iff₀ (by linarith)] at hx
  have hl := log_pos hx''
  have hD : 0 ≤ D := by unfold D; positivity
  have hu : log C+B*log (log x) ≤ D*(log (log x))^2 := by
    have hh := mul_le_mul_of_nonneg_right (le_abs_self B) (zero_le_one.trans hx')
    have hj := mul_le_mul_of_nonneg_left hx' (abs_nonneg (log C))
    have hi := mul_le_mul_of_nonneg_left (show log (log x) ≤ (log (log x))^2 by nlinarith) hD
    unfold D at *
    nlinarith [le_abs_self (log C)]
  have he := hu.trans (mul_le_mul_of_nonneg_right hx (sq_nonneg _))
  conv_lhs => lhs; lhs; rw [← exp_log hC]
  rw [prefixDecay,prefixDecay,rpow_def_of_pos hl,← exp_add,← exp_add,exp_le_exp]
  linarith

theorem prefixDecay_dominates {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (t : ℝ) :
    ∀ᶠ x : ℝ in atTop, exp (-c*(log x)^a) ≤ prefixDecay t x := by
  have hm := (isLittleO_log_rpow_rpow_atTop 3 ha).bound
    (div_pos hc (show 0 < |t|+1 by positivity))
  filter_upwards [tendsto_log_atTop.eventually hm,tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with x hx hx'
  have hn := log_nonneg hx'
  have hp := zero_le_one.trans hx'
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hx
  rw [prefixDecay,exp_le_exp]
  have hle : t*(log (log x))^3 ≤ (|t|+1)*(log (log x))^3 :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self t]) (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hx
  linarith

theorem prefixDecay_exp {C c a : ℝ} (hC : 0 < C) (B : ℝ) (hc : 0 < c) (ha : 0 < a)
    (t : ℝ) : ∀ᶠ x : ℝ in atTop,
    C*(log x)^B * exp (-c*(log x)^a) ≤ prefixDecay t x := by
  filter_upwards [prefixDecay_absorb hC B (lt_add_one t),prefixDecay_dominates hc ha (t+1),
    eventually_gt_atTop 1] with x hx hy hz
  have := log_pos hz
  exact (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ C*(log x)^B)).trans hx

theorem prefixDecay_pow {C c : ℝ} (hC : 0 < C) (B : ℝ) (hc : 0 < c) (t : ℝ) :
    ∀ᶠ x : ℝ in atTop, C*(log x)^B * x^(-c) ≤ prefixDecay t x := by
  filter_upwards [prefixDecay_exp hC B hc zero_lt_one t,eventually_gt_atTop 0] with x hx hx'
  rwa [rpow_one,mul_comm (-c),← rpow_def_of_pos hx'] at hx

end MersennePrimes
