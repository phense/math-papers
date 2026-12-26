module

public import MersennePrimes.JointPairs
import Mathlib.Tactic

/-! An exponent with a small least prime divisor is covered by one of the pairs. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

@[expose] def jointBad (K p : ℕ) := (mersenne p).minFac ≤ K*p+1

open scoped Classical

theorem joint_minFac {p : ℕ} (hp : p.Prime) :
    (mersenne p).minFac ∈ (mersenne p).primeFactors := by
  have he := one_lt_mersenne.mpr hp.one_lt
  exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime he.ne',Nat.minFac_dvd _,by omega⟩

theorem jointBad_cover {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    (orderDyad x).filter (jointBad K) ⊆ (Icc 1 K).biUnion (fun m ↦ jointPairs m x) := by
  intro p h
  obtain ⟨hp,hq⟩ := mem_filter.mp h
  have he := ((mem_orderDyad hx).mp hp).1
  have hh := joint_minFac he
  obtain ⟨hm,_,hmq⟩ := cofactorIndex_eq he hh
  refine mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨hm,?_⟩,mem_filter.mpr ⟨hp,by rwa [hmq]⟩⟩
  apply Nat.le_of_mul_le_mul_left _ he.pos
  unfold jointBad at hq
  rw [mul_comm K] at hq
  omega

theorem jointBad_card {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    (((orderDyad x).filter (jointBad K)).card:ℝ) ≤
      ∑ m ∈ Icc 1 K, ((jointPairs m x).card:ℝ) := by
  exact_mod_cast (card_le_card (jointBad_cover hx K)).trans card_biUnion_le

end MersennePrimes
