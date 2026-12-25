module

public import MersennePrimes.ChoiceUpper
import Mathlib.Tactic

/-! One or two forbidden residues at each prime in the integer sieve. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

@[expose] def pairResidues (S : Finset ℕ) (p : ℕ) : Finset ℕ :=
  if p ∈ S then {0,1} else {0}

theorem pairResidues_card (S : Finset ℕ) (p : ℕ) :
    (pairResidues S p).card = if p ∈ S then 2 else 1 := by
  by_cases h : p ∈ S <;> simp [pairResidues,h]

theorem pairResidues_bounds {S : Finset ℕ} (hs : ∀ l ∈ S, 3 ≤ l)
    {p : ℕ} (hp : p.Prime) :
    (∀ a ∈ pairResidues S p, a < p) ∧ (pairResidues S p).card ≤ 2 ∧
      choiceWeight (pairResidues S) p ≤ 1-1/3 := by
  have hh : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  refine ⟨?_,?_,?_⟩
  · intro a ha
    unfold pairResidues at ha
    split at ha
    · simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hp.pos
      · exact hp.one_lt
    · rw [mem_singleton] at ha
      exact ha.symm ▸ hp.pos
  · rw [pairResidues_card]
    split <;> decide
  · rw [choiceWeight,pairResidues_card,div_le_iff₀ hp0]
    split
    · rename_i h
      have hl : (3:ℝ) ≤ p := by exact_mod_cast hs p h
      push_cast
      linarith
    · push_cast
      linarith

theorem pairResidues_product {P S : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    (hs : ∀ l ∈ S, 3 ≤ l) (ht : S ⊆ P) :
    ∏ p ∈ P, (1-choiceWeight (pairResidues S) p) ≤
      (∏ p ∈ P, (1-1/(p:ℝ))) * ∏ p ∈ S, (1-1/(p:ℝ)) := by
  have he : S = P.filter (· ∈ S) := by ext p; simp; exact fun h ↦ ht h
  conv_rhs => rhs; rw [he,prod_filter]
  rw [← prod_mul_distrib]
  apply prod_le_prod₀
  · intro p h
    linarith [(pairResidues_bounds hs (hp p h)).2.2]
  · intro p h
    rw [choiceWeight,pairResidues_card]
    by_cases h' : p ∈ S
    · rw [ite_eq_left h',ite_eq_left h']
      push_cast
      rw [show 2/(p:ℝ) = 2*(1/(p:ℝ)) by ring]
      nlinarith [sq_nonneg (1/(p:ℝ))]
    · simp [h']

theorem pairResidues_subset {z X : ℝ} (hz : 0 ≤ z) (hx : z ≤ X)
    {S : Finset ℕ} :
    missedDivisors (orderDyad X) S ⊆
      choiceSift (pairResidues S) (Nat.primesLE ⌊z⌋₊) (⌊2*X⌋₊+1) := by
  intro q hq
  obtain ⟨hq,h⟩ := mem_filter.mp hq
  obtain ⟨hp,hl,hr⟩ := (mem_orderDyad (hz.trans hx)).mp hq
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hr)),?_⟩
  intro p hpp
  obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp hpp
  have hpq : p < q := by exact_mod_cast (((Nat.le_floor_iff hz).mp h₁).trans hx).trans_lt hl
  have hn : q%p ≠ 0 := by
    intro he
    exact hpq.ne ((Nat.prime_dvd_prime_iff_eq h₂ hp).mp (Nat.dvd_of_mod_eq_zero he))
  unfold pairResidues
  split
  · rename_i hps
    intro he
    have hu := (mem_insert.mp he).resolve_left hn
    have he' : q ≡ 1 [MOD p] := by
      rw [Nat.ModEq,Nat.mod_eq_of_lt h₂.one_lt]
      exact mem_singleton.mp hu
    exact h p hps ((Nat.modEq_iff_dvd' hp.one_le).mp he'.symm)
  · simpa only [mem_singleton] using hn

end MersennePrimes
