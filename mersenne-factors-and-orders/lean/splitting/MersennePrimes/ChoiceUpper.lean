module

public import MersennePrimes.ChoiceMass
public import MersennePrimes.ChoiceLevel
import Mathlib.Tactic

/-! The exact part of the bounded block sieve needed for integer samples. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

@[expose] def choiceSift (R : ℕ → Finset ℕ) (P : Finset ℕ) (N : ℕ) :=
  (range N).filter fun n ↦ ∀ p ∈ P, n%p ∉ R p

@[expose] def ChoiceUpper : Prop :=
  ∀ C : ℝ, ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (z : ℝ), 2 ≤ z → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ z) → ∀ R : ℕ → Finset ℕ,
    (∀ p ∈ P, 0 ≤ choiceWeight R p ∧ choiceWeight R p ≤ 1-1/3) →
    (∀ v : ℝ, 1 < v → ∑ p ∈ P.filter (fun p : ℕ ↦ v < (p:ℝ) ∧ (p:ℝ) ≤ v^2), choiceWeight R p ≤ C) →
      ((choiceSift R P N).card:ℝ) ≤ K*((N:ℝ)*∏ p ∈ P, (1-choiceWeight R p)) +
        K*∑ D ∈ choiceLevel P (z^10),
          |((choiceHits R D N).card:ℝ)-(N:ℝ)*∏ p ∈ D, choiceWeight R p|

theorem choiceUpper_bound (hi : ChoiceUpper) (hh : PrimeHarmonicEstimate) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (z : ℝ), 2 ≤ z → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ z) → ∀ R : ℕ → Finset ℕ,
    (∀ p ∈ P, (∀ a ∈ R p, a < p) ∧ (R p).card ≤ 2 ∧ choiceWeight R p ≤ 1-1/3) →
      ((choiceSift R P N).card:ℝ) ≤ K*((N:ℝ)*∏ p ∈ P, (1-choiceWeight R p)) +
        K*z^20 := by
  obtain ⟨C,hC⟩ := primeHarmonic_block hh
  obtain ⟨K,hK,h⟩ := hi (2*C)
  refine ⟨K,hK,fun N z hz P hp R hr ↦ ?_⟩
  have he := h N z hz P hp R (fun p h ↦
    ⟨show 0 ≤ choiceWeight R p by unfold choiceWeight; positivity,(hr p h).2.2⟩) (by
      intro v hv
      let S := P.filter (fun p : ℕ ↦ v < (p:ℝ) ∧ (p:ℝ) ≤ v^2)
      have hh' := hC v hv S (fun p h ↦ ⟨(hp p (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hh' zero_le_two)
      rw [mul_sum]
      refine sum_le_sum fun p h ↦ ?_
      rw [choiceWeight,mul_one_div]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast (hr p (mem_filter.mp h).1).2.1) (Nat.cast_nonneg _))
  have hz0 : 0 < z := by linarith
  have hu := choiceHits_error (P := P) (fun p h ↦ (hp p h).1)
    (R := R) (fun p h ↦ (hr p h).1) (by positivity : 0 ≤ z^10) N
  rw [← pow_mul] at hu
  exact he.trans (add_le_add_right (mul_le_mul_of_nonneg_left hu hK.le) _)

end MersennePrimes
