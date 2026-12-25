module

public import MersennePrimes.ChoiceChunks
import Mathlib.Tactic

/-! Sum the distribution errors of all squarefree products up to the sieve level. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

@[expose] def choiceLevel (P : Finset ℕ) (Z : ℝ) :=
  P.powerset.filter fun D ↦ ((∏ p ∈ D, p : ℕ):ℝ) ≤ Z

theorem choiceLevel_card {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) {Z : ℝ} (hz : 0 ≤ Z) :
    ((choiceLevel P Z).card:ℝ) ≤ Z := by
  have he (D : Finset ℕ) (hD : D ∈ choiceLevel P Z) : ∀ p ∈ D, p.Prime :=
    fun p h ↦ hp p (mem_powerset.mp (mem_filter.mp hD).1 h)
  have hh : (choiceLevel P Z).card ≤ (Icc 1 ⌊Z⌋₊).card := by
    apply card_le_card_of_injOn (fun D ↦ ∏ p ∈ D, p)
    · intro D hD
      exact mem_Icc.mpr ⟨prod_pos fun p h ↦ (he D hD _ h).pos,
        Nat.le_floor (mem_filter.mp hD).2⟩
    · intro D hD E hE h
      exact (Nat.primeFactors_prod (he D hD)).symm.trans
        ((congrArg Nat.primeFactors h).trans (Nat.primeFactors_prod (he E hE)))
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
  exact (Nat.le_floor_iff hz).mp hh

@[expose] def choiceWeight (R : ℕ → Finset ℕ) (p : ℕ) := (R p).card/(p:ℝ)

theorem choiceHits_error {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    {R : ℕ → Finset ℕ} (hr : ∀ p ∈ P, ∀ a ∈ R p, a < p) {Z : ℝ} (hz : 0 ≤ Z) (N : ℕ) :
    ∑ D ∈ choiceLevel P Z, |((choiceHits R D N).card:ℝ)-(N:ℝ)*∏ p ∈ D, choiceWeight R p| ≤
      Z^2 := by
  calc
    _ ≤ ∑ _D ∈ choiceLevel P Z, Z := by
      refine sum_le_sum fun D hD ↦ ?_
      obtain ⟨hs,he⟩ := mem_filter.mp hD
      have hh := mem_powerset.mp hs
      have hp' : ∀ p ∈ D, p.Prime := fun p h ↦ hp p (hh h)
      have hd := choiceHits_remainder R (D := D) (prod_pos fun p h ↦ (hp' p h).pos) N
      dsimp only at hd
      rw [choiceHits_period hp' (fun p h ↦ hr p (hh h)),Nat.cast_prod,Nat.cast_prod] at hd
      simp only [choiceWeight,prod_div_distrib]
      rw [Nat.cast_prod] at he
      exact hd.trans he
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,sq]
      exact mul_le_mul_of_nonneg_right (choiceLevel_card hp hz) hz

end MersennePrimes
