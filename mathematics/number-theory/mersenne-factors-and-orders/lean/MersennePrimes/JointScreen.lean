module

public import MersennePrimes.JointTotient
public import MersennePrimes.WeightedUpper
import Mathlib.Tactic

/-! The odd sieving primes coprime to the index and the cost of the missing factors. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

@[expose] def jointScreen (m : ℕ) (z : ℝ) :=
  Nat.primesLE ⌊z⌋₊ \ (Nat.primesLE ⌊z⌋₊).filter (· ∣ 2*m)

theorem mem_jointScreen {m p : ℕ} {z : ℝ} (hz : 0 ≤ z) :
    p ∈ jointScreen m z ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z ∧ ¬ p ∣ m := by
  simp only [jointScreen,Finset.mem_sdiff,mem_filter,Nat.mem_primesLE,Nat.le_floor_iff hz]
  constructor
  · rintro ⟨⟨hu,hp⟩,h⟩
    have hne : p ≠ 2 := fun he ↦ h ⟨⟨hu,hp⟩,by rw [he]; exact dvd_mul_right 2 m⟩
    exact ⟨hp,by have := hp.two_le; omega,hu,fun hd ↦ h ⟨⟨hu,hp⟩,dvd_mul_of_dvd_right hd _⟩⟩
  rintro ⟨hp,hl,hu,hd⟩
  refine ⟨⟨hu,hp⟩,fun h ↦ ?_⟩
  have he := (hp.dvd_mul.mp h.2).resolve_right hd
  exact (by omega : p ≠ 2) ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp he)

theorem jointScreen_product {m : ℕ} (hm : 0 < m) (z : ℝ) :
    ∏ p ∈ jointScreen m z, (1-1/(p:ℝ)) ≤
      (∏ p ∈ Nat.primesLE ⌊z⌋₊, (1-1/(p:ℝ)))*jointRatio m := by
  let T := (Nat.primesLE ⌊z⌋₊).filter (· ∣ 2*m)
  have he : (∏ p ∈ jointScreen m z, (1-1/(p:ℝ))) * ∏ p ∈ T, (1-1/(p:ℝ)) =
      ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1-1/(p:ℝ)) := prod_sdiff (filter_subset _ _)
  have ht : T ⊆ (2*m).primeFactors := by
    intro p hp
    obtain ⟨hh,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hh,hd,by positivity⟩
  have hpos (p : ℕ) (h : p.Prime) : 0 ≤ 1-1/(p:ℝ) := by
    rw [sub_nonneg,div_le_one (by exact_mod_cast h.pos : 0 < (p:ℝ))]
    exact_mod_cast h.one_le
  have hl : ∏ p ∈ (2*m).primeFactors, (1-1/(p:ℝ)) ≤ ∏ p ∈ T, (1-1/(p:ℝ)) :=
    prod_le_prod_of_subset_of_le_one₀ ht
      (fun p h ↦ hpos p (Nat.prime_of_mem_primeFactors h)) (fun _ _ _ ↦ by simp)
  have hh : 0 ≤ ∏ p ∈ jointScreen m z, (1-1/(p:ℝ)) :=
    prod_nonneg fun p h ↦ hpos p (Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1)
  have hd := Nat.totient_pos.mpr (by omega : 0 < 2*m)
  rw [jointRatio,← mul_div_assoc,le_div_iff₀ (by positivity),jointTotient_prod]
  exact (show _ = (∏ p ∈ jointScreen m z, (1-1/(p:ℝ))) *
      (∏ p ∈ (2*m).primeFactors, (1-1/(p:ℝ))) * ((2*m:ℕ):ℝ) by ring).trans_le
    (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hl hh).trans_eq he) (Nat.cast_nonneg _))

end MersennePrimes
