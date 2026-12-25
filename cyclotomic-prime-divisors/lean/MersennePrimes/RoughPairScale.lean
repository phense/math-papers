module

public import MersennePrimes.RoughPairForms
import Mathlib.Tactic

/-! A common sieve cutoff for every complement of length at least a fixed power. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem roughPair_reference :
    ∀ᶠ y : ℝ in atTop, ∃ z : ℕ, 1 ≤ z ∧ (z:ℝ) ≤ y ∧
      ∀ d : ℕ, freeThrough z d → ∀ Y : ℝ, y ≤ Y →
        ((roughPairForms d z Y).card:ℝ) ≤ 257*(Y/(log y)^2) := by
  filter_upwards [pair_scale_error,eventually_gt_atTop 1] with y he hy
  obtain ⟨z,hz,hz',hl⟩ := pair_square_level hy.le
  have hp := zero_lt_one.trans hy
  have hlog := log_pos hy
  have h1 : (1:ℝ) ≤ z := by exact_mod_cast hz
  have hzy : (z:ℝ) ≤ √y := (show (z:ℝ) ≤ (z:ℝ)^2 by nlinarith).trans hz'
  have hz0 : (z:ℝ) ≤ y := hzy.trans (by nlinarith [Real.sq_sqrt hp.le])
  refine ⟨z,hz,hz0,fun d hd Y hY ↦ ?_⟩
  have hY0 := hp.trans_le hY
  have hm := pair_denominator_bound hy hz hl (by decide : 1 ≤ (1:ℕ))
    (by norm_num : (1:ℤ) ≠ 0)
  norm_num [show Nat.totient 2 = 1 by decide] at hm
  have hs : Y/(BoundingSieve.twoStep (2*d) 1 Y z).selbergSum z ≤ 256*(Y/(log y)^2) := by
    rw [pair_selberg_eq hd Y y]
    calc
      _ = (Y/y)*(y/(BoundingSieve.twoStep 1 1 y z).selbergSum z) := by
        rw [← mul_div_assoc,div_mul_cancel₀ _ hp.ne']
      _ ≤ (Y/y)*(256*(y/(log y)^2)) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by field_simp
  have ht := (he z hz hz').trans (div_le_div_of_nonneg_right hY (sq_nonneg _))
  exact (roughPairForms_upper hz hY0.le).trans (by linarith [Nat.cast_nonneg (α := ℝ) z])

theorem roughPair_uniform {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℝ in atTop, ∃ z : ℕ, 1 ≤ z ∧ (z:ℝ) ≤ X^a ∧
      ∀ d : ℕ, freeThrough (X^a) d → ∀ Y : ℝ, X^a ≤ Y →
        ((roughPairForms d z Y).card:ℝ) ≤ (257/a^2)*(Y/(log X)^2) := by
  filter_upwards [(tendsto_rpow_atTop ha).eventually roughPair_reference,
    eventually_gt_atTop 1] with X he hx
  obtain ⟨z,hz,hz',h⟩ := he
  refine ⟨z,hz,hz',fun d hd Y hy ↦ (h d (freeThrough_mono hz' hd) Y hy).trans_eq ?_⟩
  rw [Real.log_rpow (zero_lt_one.trans hx)]
  ring

end MersennePrimes
