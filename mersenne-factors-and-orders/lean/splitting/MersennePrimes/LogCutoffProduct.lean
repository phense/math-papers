module

public import MersennePrimes.LogCutoffMass
import Mathlib.Tactic

/-! A product estimate and a subsieve estimate uniform in the whole discount interval. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem cutoffPrimes_product (hh : PrimeHarmonicEstimate) :
    ∀ᶠ X : ℝ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ∏ l ∈ cutoffPrimes X, (1-(1-s)*(1/(l:ℝ))) ≤ exp cutoffLoss*cutoffRatio X^(1-s) := by
  filter_upwards [cutoffPrimes_mass hh,cutoffRatio_range,eventually_gt_atTop 1]
    with X he hr hx s hs hs'
  calc
    _ ≤ ∏ l ∈ cutoffPrimes X, exp (-((1-s)*(1/(l:ℝ)))) := by
      refine prod_le_prod₀ ?_ fun l _ ↦ by linarith [Real.add_one_le_exp (-((1-s)*(1/(l:ℝ))))]
      intro l h
      have hp : (1:ℝ) < l := by exact_mod_cast ((mem_cutoffPrimes hx).mp h).1.one_lt
      rw [mul_one_div,sub_nonneg,div_le_iff₀ (by linarith)]
      linarith
    _ = exp (-((1-s)*∑ l ∈ cutoffPrimes X, 1/(l:ℝ))) := by
      rw [mul_sum,← sum_neg_distrib,Real.exp_sum]
    _ ≤ _ := by
      rw [Real.rpow_def_of_pos hr.1,← exp_add,exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hs'),mul_nonneg hs cutoffLoss_pos.le]

theorem cutoffRatio_error :
    ∀ᶠ X : ℝ in atTop, ∀ s : ℝ, 0 ≤ s →
      X/(log X)^2 ≤ X/log X * cutoffRatio X^(1-s) := by
  filter_upwards [cutoffRatio_range,eventually_gt_atTop 1] with X hr hx s hs
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  calc
    _ = X/log X*(1/log X) := by field_simp
    _ ≤ X/log X*cutoffRatio X := mul_le_mul_of_nonneg_left hr.2.2 (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2.1
        (show 1-s ≤ 1 by linarith))

theorem cutoffPrimes_sift (hf : SiftEstimate) (hh : PrimeHarmonicEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ∑ q ∈ orderDyad X, divisorDiscount s (cutoffPrimes X) q ≤
        C*(X/log X)*cutoffRatio X^(1-s) := by
  obtain ⟨A,B,hA,hB,he⟩ := hf
  refine ⟨A*exp cutoffLoss+B,by positivity,?_⟩
  filter_upwards [he,cutoffPrimes_product hh,cutoffPrimes_sieve,cutoffRatio_error,
    eventually_gt_atTop 1] with X hsift hp hn hr hx s hs hs'
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  have h := discounted_sieve hs hs' (cutoffPrimes X) (orderDyad X) (A*(X/log X))
    (B*(X/(log X)^2)) (fun l ↦ 1/(l:ℝ)) (fun T hT ↦ hsift T fun l h ↦ hn l (hT h))
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left (hp s hs hs') (by positivity))
    (mul_le_mul_of_nonneg_left (hr s hs) hB.le)).trans_eq (by ring))

end MersennePrimes
