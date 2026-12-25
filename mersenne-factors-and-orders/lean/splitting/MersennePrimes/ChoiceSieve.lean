module

public import MersennePrimes.ChoicePair
public import MersennePrimes.ChoiceRoot
import Mathlib.Tactic

/-! Deduce the uniform prime-modulus sieve from a bounded block inequality. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem siftEstimate_of_choice (hi : ChoiceUpper) (hh : PrimeHarmonicEstimate) : SiftEstimate := by
  obtain ⟨K,hK,h⟩ := choiceUpper_bound hi hh
  obtain ⟨C,hC,h'⟩ := choiceRoot_product hh
  refine ⟨3*K*C,K,by positivity,hK,?_⟩
  filter_upwards [h',choiceRoot_error,choiceRoot_tests,eventually_gt_atTop 1] with X hc hr hz hx
  intro S hs
  let P := Nat.primesLE ⌊choiceRoot X⌋₊
  let N := ⌊2*X⌋₊+1
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  have hz0 : 0 ≤ choiceRoot X := by linarith [hz.1]
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ (p:ℝ) ≤ choiceRoot X :=
    ⟨(Nat.mem_primesLE.mp h).2,(Nat.le_floor_iff hz0).mp (Nat.mem_primesLE.mp h).1⟩
  have ht : S ⊆ P := fun p h ↦ Nat.mem_primesLE.mpr
    ⟨Nat.le_floor (hs p h).2.2,(hs p h).1⟩
  have hs' (l : ℕ) (h : l ∈ S) : 3 ≤ l := (hs l h).2.1
  have he := h N (choiceRoot X) hz.1 P hp (pairResidues S)
    (fun p h ↦ pairResidues_bounds hs' (hp p h).1)
  have hu := pairResidues_product (P := P) (fun p h ↦ (hp p h).1) hs' ht
  have hs0 : 0 ≤ ∏ p ∈ S, (1-1/(p:ℝ)) := by
    refine prod_nonneg fun p h ↦ ?_
    have hp' : (3:ℝ) ≤ p := by exact_mod_cast hs' p h
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have hv := hu.trans (mul_le_mul_of_nonneg_right hc hs0)
  have hn : (N:ℝ) ≤ 3*X := by
    rw [show N = ⌊2*X⌋₊+1 by rfl,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (by positivity : 0 ≤ 2*X)]
  refine (Nat.cast_le.mpr (card_le_card (pairResidues_subset (S := S) hz0 hz.2))).trans
    (he.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hr hK.le)))
  have hb := (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg N)).trans
    (mul_le_mul_of_nonneg_right hn (mul_nonneg (by positivity) hs0))
  exact (mul_le_mul_of_nonneg_left hb hK.le).trans_eq (by ring)

end MersennePrimes
