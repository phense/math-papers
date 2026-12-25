module

public import MersennePrimes.DiscountSieve
import Mathlib.Tactic

/-! A common lower bound for all subsieves gives a lower bound for the weighted sum. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

theorem discounted_lower {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (S Q : Finset ℕ)
    (A B : ℝ) (w : ℕ → ℝ)
    (h : ∀ T ⊆ S, ((missedDivisors Q T).card:ℝ) ≥ A*(∏ l ∈ T, (1-w l))+B) :
    ∑ q ∈ Q, divisorDiscount s S q ≥ A*(∏ l ∈ S, (1-(1-s)*w l))+B := by
  induction S using Finset.induction_on generalizing Q A with
  | empty =>
    simpa [divisorDiscount,missedDivisors] using h ∅ (empty_subset _)
  | @insert l S hl ih =>
    have h1 := ih Q A (fun T hT ↦ h T (hT.trans (subset_insert _ _)))
    have h2 := ih (Q.filter (fun q ↦ ¬l ∣ q-1)) (A*(1-w l)) (by
      intro T hT
      have hh := h (insert l T) (insert_subset_insert l hT)
      rw [missedDivisors_step,mul_assoc]
      rwa [prod_insert (fun h ↦ hl (hT h))] at hh)
    rw [divisorDiscount_step hl,prod_insert hl]
    refine ge_trans (add_le_add (mul_le_mul_of_nonneg_left h1 hs)
      (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hu))) (ge_of_eq ?_)
    ring

end MersennePrimes
