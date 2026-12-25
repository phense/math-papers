module

public import MersennePrimes.KummerTail
import Mathlib.Tactic

/-! Recover the product of local factors from an exponential sieve bound. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem reciprocal_exp_lower {x : ℝ} (h : 1 < x) :
    exp (-(1/(x-1))) ≤ 1-1/x := by
  have hx : 0 < x := by linarith
  have hh : 0 < x-1 := by linarith
  rw [exp_neg,← one_div]
  refine (one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp (1/(x-1)))).trans_eq ?_
  field_simp
  ring

theorem reciprocal_product_lower {S : Finset ℕ} (hs : ∀ l ∈ S, 1 < l) :
    exp (-(∑ l ∈ S, 1/(l:ℝ))) ≤ exp 1 * ∏ l ∈ S, (1-1/(l:ℝ)) := by
  have ht := splitCost_tail (by decide : 0 < 1) S hs
  rw [Nat.cast_one,div_one] at ht
  have he : ∑ l ∈ S, 1/((l:ℝ)-1) =
      (∑ l ∈ S, 1/(l:ℝ)) + ∑ l ∈ S, 1/((l:ℝ)*(l-1:ℝ)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun l hl ↦ ?_
    have : 1 < (l:ℝ) := by exact_mod_cast hs l hl
    have hp : 0 < (l:ℝ) := by linarith
    have hd : 0 < (l:ℝ)-1 := by linarith
    field_simp
    ring
  calc
    _ ≤ exp (1 + -(∑ l ∈ S, 1/((l:ℝ)-1))) := exp_le_exp.mpr (by linarith)
    _ ≤ _ := by
      rw [exp_add,← sum_neg_distrib,exp_sum]
      exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le)
        (fun l hl ↦ reciprocal_exp_lower (by exact_mod_cast hs l hl))) (exp_pos _).le

end MersennePrimes
