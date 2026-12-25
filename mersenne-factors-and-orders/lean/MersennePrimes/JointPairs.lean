module

public import MersennePrimes.JointShift
public import MersennePrimes.JointScreened
public import MersennePrimes.CofactorIndex
import Mathlib.Tactic

/-! An exponent with a prime divisor of multiplier m supplies a screened prime. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

@[expose] def jointPairs (m : ℕ) (x : ℝ) :=
  (orderDyad x).filter (fun p ↦ p*m+1 ∈ (mersenne p).primeFactors)

theorem jointPairs_screen {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 2 ≤ x)
    (hz : (m:ℝ) ≤ jointDepth x) {p : ℕ} (hp : p ∈ jointPairs m x) :
    p*m+1 ∈ jointScreened m (jointShift m x) := by
  have hx₀ : 0 < x := by linarith
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  obtain ⟨hp',hl,hu⟩ := (mem_orderDyad hx₀.le).mp ha
  have hq := Nat.prime_of_mem_primeFactors hb
  have hm₀ : (0:ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨h₁,h₂⟩ := jointShift_depth hm hx hz
  rw [mem_jointScreened (hx₀.le.trans (jointShift_range hm hx).1)]
  refine ⟨hq,?_,?_,?_,?_⟩
  · rw [jointShift,Nat.cast_add,Nat.cast_mul,Nat.cast_one,mul_comm (p:ℝ)]
    exact add_lt_add_left (mul_lt_mul_of_pos_left hl hm₀) _
  · rw [jointShift,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_right hu hm₀.le]
  · have he : cofactorIndex p (p*m+1) = m := by
      exact Nat.eq_of_mul_eq_mul_left hp'.pos (Nat.add_right_cancel (cofactorIndex_eq hp' hb).2.2)
    exact cofactorIndex_split hp' hb (dvd_of_eq he.symm)
  intro l h hd
  obtain ⟨hl',_,hle,hn⟩ := (mem_jointScreen (hm₀.le.trans h₁)).mp h
  rw [Nat.add_sub_cancel] at hd
  have he := (Nat.prime_dvd_prime_iff_eq hl' hp').mp ((hl'.dvd_mul.mp hd).resolve_right hn)
  exact (not_le_of_gt hl) (by rw [← he]; exact hle.trans h₂)

theorem jointPairs_card {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 2 ≤ x)
    (hz : (m:ℝ) ≤ jointDepth x) :
    (jointPairs m x).card ≤ (jointScreened m (jointShift m x)).card := by
  refine card_le_card_of_injOn (fun p ↦ p*m+1)
    (fun p hp ↦ jointPairs_screen hm hx hz hp) ?_
  intro p _ q _ he
  exact Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel he)

end MersennePrimes
