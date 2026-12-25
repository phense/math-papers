module

public import MersennePrimes.OneFormLevel
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! A power level below a square root gives uniform control of the one-form remainder. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem oneForm_error {a ε : ℝ} (ha : 0 < a) (hu : 2*a < 1) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop,
      (⌊y^a⌋₊:ℝ)+(⌊y^a⌋₊:ℝ)^2 ≤ ε*(y/log y) := by
  have hh := (isLittleO_log_rpow_atTop (sub_pos.mpr hu)).bound (half_pos he)
  filter_upwards [hh,eventually_gt_atTop 1] with y hh hy
  have hy0 := zero_lt_one.trans hy
  have hl := log_pos hy
  have h1 := one_le_rpow hy.le ha.le
  rw [Real.norm_of_nonneg hl.le,Real.norm_of_nonneg (by positivity),
    Real.rpow_sub hy0,Real.rpow_one,show 2*a = a*((2:ℕ):ℝ) by push_cast; ring,
    Real.rpow_mul_natCast hy0.le] at hh
  have hz := Nat.floor_le (by positivity : 0 ≤ y^a)
  calc
    _ ≤ y^a+(y^a)^2 := add_le_add hz (pow_le_pow_left₀ (by positivity) hz _)
    _ ≤ 2*(y^a)^2 := by nlinarith
    _ ≤ _ := by
      rw [← mul_div_assoc,le_div_iff₀ hl]
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hh
      linarith

theorem oneForm_power {a ε : ℝ} (ha : 0 < a) (hu : 2*a < 1) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ b : ℤ,
      (Int.linearFormsPrimeCount 1 (fun _ ↦ ↑k) (fun _ ↦ b) y:ℝ) ≤
        (1/a+ε)*((k:ℝ)/k.totient)*(y/log y) := by
  filter_upwards [oneForm_error ha hu he,eventually_gt_atTop 1] with y hr hy k hk b
  have hy0 := zero_lt_one.trans hy
  have hl := log_pos hy
  have h1 := one_le_rpow hy.le ha.le
  have hz := Nat.le_floor (by simpa using h1 : ((1:ℕ):ℝ) ≤ y^a)
  have hc : 1 ≤ (k:ℝ)/k.totient := (one_le_div
    (by exact_mod_cast Nat.totient_pos.mpr hk)).mpr (by exact_mod_cast Nat.totient_le k)
  have hh := log_le_log (by positivity) (Nat.lt_floor_add_one (y^a)).le
  rw [Real.log_rpow hy0] at hh
  refine (oneForm_level hk b hy0.le hz).trans ?_
  have hlow := div_le_div_of_nonneg_left hy0.le (by positivity : 0 < a*log y) hh
  have he' : ε*(y/log y) ≤ ((k:ℝ)/k.totient)*(ε*(y/log y)) :=
    le_mul_of_one_le_left (by positivity) hc
  refine (add_le_add (mul_le_mul_of_nonneg_left hlow (zero_le_one.trans hc))
    (hr.trans he')).trans_eq ?_
  ring

theorem oneForm_uniform {A : ℝ} (hA : 2 < A) :
    ∀ᶠ y : ℝ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ b : ℤ,
      (Int.linearFormsPrimeCount 1 (fun _ ↦ ↑k) (fun _ ↦ b) y:ℝ) ≤
        A*((k:ℝ)/k.totient)*(y/log y) := by
  let B := (A+2)/2
  have hb : 2 < B := by unfold B; linarith
  have hb0 : 0 < B := by linarith
  have ha : 2*(1/B) < 1 := by rw [← mul_div_assoc,div_lt_iff₀ hb0]; linarith
  have h := oneForm_power (by positivity : 0 < 1/B) ha (show 0 < A-B by unfold B; linarith)
  rwa [show 1/(1/B)+(A-B) = A by rw [one_div_one_div]; ring] at h

end MersennePrimes
