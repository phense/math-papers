module

public import MersennePrimes.ResidueUpper
public import PaperLib.NumberTheory.Sieve.TypeIIPerron
import Mathlib.Tactic

/-! Uniform estimates for all omitted classes up to the fourth root of the counting height. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset ArithmeticFunction Filter

theorem logarithmicIntegral_upper :
    ∀ᶠ X : ℝ in atTop, TauCeti.Real.logIntegral X ≤ 2*(X/log X) := by
  filter_upwards [TauCeti.Real.logIntegral_isEquivalent_div_log.isLittleO.bound zero_lt_one,
    eventually_gt_atTop (1:ℝ)] with X h hx
  have hp := Real.log_pos hx
  simp only [Pi.sub_apply,Real.norm_eq_abs,one_mul,abs_of_pos (show 0 < X/log X by positivity)]
    at h
  linarith [(abs_le.mp h).2]

theorem residue_error :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop,
      (∑ d ∈ Icc 1 ⌊X^(1/4:ℝ)⌋₊, maxPiModError X d) ≤ B*(X/(log X)^2) := by
  obtain ⟨A,_,B,hB,h⟩ := exists_bombieri_vinogradov_maxPiModError 2 zero_lt_two
  obtain ⟨X₀,_,h₀⟩ := Real.exists_threshold_rpow_log_le A (1/4) (by norm_num)
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop X₀,eventually_ge_atTop (2:ℝ)] with X hx hx'
  have hh : 1 < X := by linarith
  have hp := Real.log_pos hh
  have hq : X^(1/4:ℝ) ≤ √X / (log X)^A := by
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (h₀ X hx) (by positivity : 0 ≤ X^(1/4:ℝ))).trans_eq ?_
    rw [← Real.rpow_add (by linarith : 0 < X),Real.sqrt_eq_rpow]
    norm_num
  simpa only [Real.rpow_two,mul_div_assoc] using h X hx' _ hq

theorem avoidClass_uniform :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ X : ℝ in atTop,
      ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 ≤ q ∧ (q:ℝ) ≤ X^(1/4:ℝ)) →
      ∀ a : ℕ, a.Coprime (∏ q ∈ S, q) →
        ((avoidClass X S a).card:ℝ) ≤ A*(X/log X)*exp (-(∑ q ∈ S, 1/(q:ℝ))) +
          B*(X/(log X)^2) := by
  obtain ⟨C,hC,h⟩ := residue_upper
  obtain ⟨B,hB,hb⟩ := residue_error
  refine ⟨C*2,B,by positivity,hB,?_⟩
  filter_upwards [logarithmicIntegral_upper,hb,eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually (eventually_ge_atTop 2)]
    with X hl he hx hy
  intro S hs a ha
  refine (h hx hy hs ha).trans (add_le_add ?_ he)
  rw [mul_assoc C 2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hC.le) (exp_pos _).le

end MersennePrimes
