module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Averaging all subsieves with one discount for each failed divisibility test. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

@[expose] def missedDivisors (Q S : Finset ℕ) :=
  Q.filter fun q ↦ ∀ l ∈ S, ¬ l ∣ q-1

@[expose] def divisorDiscount (s : ℝ) (S : Finset ℕ) (q : ℕ) :=
  s^(S.filter fun l ↦ l ∣ q-1).card

theorem divisorDiscount_step {l : ℕ} {S : Finset ℕ} (hl : l ∉ S) (Q : Finset ℕ) (s : ℝ) :
    ∑ q ∈ Q, divisorDiscount s (insert l S) q =
      s*(∑ q ∈ Q, divisorDiscount s S q) +
        (1-s)*(∑ q ∈ Q with ¬ l ∣ q-1, divisorDiscount s S q) := by
  rw [sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  have h : l ∉ S.filter (fun m ↦ m ∣ q-1) := fun he ↦ hl (mem_filter.mp he).1
  by_cases hd : l ∣ q-1
  · simp [divisorDiscount,filter_insert,hd,h,pow_succ,mul_comm]
  · simp only [divisorDiscount,filter_insert,hd,↓reduceIte,not_false_eq_true]
    ring

theorem missedDivisors_step (l : ℕ) (S Q : Finset ℕ) :
    missedDivisors (Q.filter (fun q ↦ ¬ l ∣ q-1)) S = missedDivisors Q (insert l S) := by
  ext q
  simp only [missedDivisors,mem_filter,forall_mem_insert,and_assoc]

theorem discounted_sieve {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (S Q : Finset ℕ)
    (A B : ℝ) (w : ℕ → ℝ)
    (h : ∀ T ⊆ S, ((missedDivisors Q T).card:ℝ) ≤ A*(∏ l ∈ T, (1-w l))+B) :
    ∑ q ∈ Q, divisorDiscount s S q ≤ A*(∏ l ∈ S, (1-(1-s)*w l))+B := by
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
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h1 hs)
      (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hu))) (le_of_eq ?_)
    ring

end MersennePrimes
