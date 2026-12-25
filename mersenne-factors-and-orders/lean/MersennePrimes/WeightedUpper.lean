module

public import MersennePrimes.ChoiceUpper
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-! The upper sieve on nonnegative weights with label q minus one. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

@[expose] def weightedSift (A P : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ q ∈ A with ∀ p ∈ P, ¬ p ∣ q-1, w q

@[expose] def weightedHits (A : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) :=
  ∑ q ∈ A with d ∣ q-1, w q

@[expose] def WeightedUpper : Prop :=
  ∀ C : ℝ, ∃ K : ℝ, 0 < K ∧ ∀ (A : Finset ℕ) (w : ℕ → ℝ), (∀ q ∈ A, 0 ≤ w q) →
    ∀ z : ℝ, 2 ≤ z → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ z) →
    ∀ (X : ℝ) (g : ℕ → ℝ), 0 ≤ X → (∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1-1/3) →
    (∀ v : ℝ, 1 < v → ∑ p ∈ P.filter (fun p : ℕ ↦ v < (p:ℝ) ∧ (p:ℝ) ≤ v^2), g p ≤ C) →
      weightedSift A P w ≤ K*(X*∏ p ∈ P, (1-g p)) +
        K*∑ D ∈ choiceLevel P (z^10),
          |weightedHits A w (∏ p ∈ D, p) - X*∏ p ∈ D, g p|

theorem weightedHits_prod (A : Finset ℕ) (w : ℕ → ℝ) {D : Finset ℕ}
    (hp : ∀ p ∈ D, p.Prime) :
    weightedHits A w (∏ p ∈ D, p) = ∑ q ∈ A with ∀ p ∈ D, p ∣ q-1, w q := by
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext q
  rw [mem_filter,mem_filter]
  refine and_congr_right fun _ ↦ ⟨fun h p h' ↦ (dvd_prod_of_mem id h').trans h,fun h ↦ ?_⟩
  apply Finset.prod_dvd_of_isRelPrime
  · intro p h₁ r h₂ hne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp _ h₁) (hp _ h₂)).mpr hne)
  exact h

end MersennePrimes
