module

public import MersennePrimes.ChoiceProduct
public import PaperLib.NumberTheory.Sieve.FundamentalLemma
import Mathlib.Tactic

/-! Extend the local sieve weights multiplicatively and check the dimension on squarefree products. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

@[expose] def choiceExtension (g : ℕ → ℝ) (d : ℕ) :=
  ∏ p ∈ d.primeFactors, g p

theorem choiceExtension_prime (g : ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    choiceExtension g p = g p := by
  rw [choiceExtension,hp.primeFactors,prod_singleton]

theorem choiceExtension_mul (P : ℕ) (g : ℕ → ℝ) :
    P.IsMultiplicativeOnDivisors (choiceExtension g) := by
  refine ⟨by simp [choiceExtension],?_⟩
  intro a b _ _ h
  rw [choiceExtension,choiceExtension,choiceExtension,h.primeFactors_mul,
    prod_union h.disjoint_primeFactors]

theorem choiceExtension_dimension {P : Finset ℕ} {g : ℕ → ℝ} {D : ℝ}
    (hd : 0 < D) (hp : ∀ p ∈ P, p.Prime)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1 - 1/3)
    (hc : ∀ v : ℝ, 1 < v → choiceAnnulus P g v (v^2) ≤ D) :
    Nat.IsOneSidedSieveDimension (∏ p ∈ P, p) (choiceExtension g)
      (3*D/log 2) (exp (6*D)) := by
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨by positivity,Real.one_le_exp_iff.mpr (by positivity),choiceExtension_mul _ _,?_,?_⟩
  · rw [Nat.primeFactors_prod hp]
    intro p h
    rw [choiceExtension_prime _ (hp p h)]
    exact ⟨(hg p h).1,lt_of_le_of_lt (hg p h).2 (by norm_num)⟩
  intro w z hw hz
  rw [Nat.primeFactors_prod hp]
  refine le_trans (le_of_eq ?_) (choiceAnnulus_product hd hg hc hw hz)
  refine prod_congr rfl fun p h ↦ ?_
  rw [choiceExtension_prime _ (hp p (mem_filter.mp h).1)]

end MersennePrimes
