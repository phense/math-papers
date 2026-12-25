module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-! Euler factors of the shifted-prime sieve, also at the prime two. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

@[expose] def jointRatio (m : ℕ) := ((2*m:ℕ):ℝ)/(2*m).totient

theorem jointTotient_prod (m : ℕ) :
    (m.totient:ℝ) = m * ∏ p ∈ m.primeFactors, (1-1/(p:ℝ)) := by
  have hh := congrArg (fun r : ℚ ↦ (r:ℝ)) (Nat.totient_eq_mul_prod_factors m)
  simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,Rat.cast_inv,
    one_div] using hh

theorem jointTotient_ratio {m : ℕ} (hm : m ≠ 0) :
    (m:ℝ)/m.totient = ∏ p ∈ m.primeFactors, (p:ℝ)/((p:ℝ)-1) := by
  rw [jointTotient_prod,div_mul_eq_div_div,div_self (by exact_mod_cast hm),
    one_div,← prod_inv_distrib]
  refine prod_congr rfl fun p hp ↦ ?_
  have h : (p:ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [one_sub_div h,inv_div]

theorem jointRatio_lower {m : ℕ} (hm : 0 < m) :
    1 ≤ (m:ℝ)/m.totient ∧ (m:ℝ)/m.totient ≤ jointRatio m := by
  have ht := Nat.totient_pos.mpr hm
  have ht' := Nat.totient_pos.mpr (by omega : 0 < 2*m)
  have he : (2*m).totient ≤ 2*m.totient := by
    rcases Nat.even_or_odd m with h | h
    · exact (Nat.totient_two_mul_of_even h).le
    rw [Nat.totient_two_mul_of_odd h]
    omega
  constructor
  · rw [one_le_div (by positivity)]
    exact_mod_cast Nat.totient_le m
  rw [jointRatio,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_left m he).trans_eq (by ring)

theorem jointRatio_pos {m : ℕ} (hm : 0 < m) : 1 ≤ jointRatio m :=
  (jointRatio_lower hm).1.trans (jointRatio_lower hm).2

theorem jointTotient_squarefree {D : Finset ℕ} (hp : ∀ p ∈ D, p.Prime) :
    ((∏ p ∈ D, p).totient:ℝ) = ∏ p ∈ D, ((p:ℝ)-1) := by
  rw [jointTotient_prod,Nat.primeFactors_prod hp,Nat.cast_prod,← prod_mul_distrib]
  refine prod_congr rfl fun p h ↦ ?_
  have hn : (p:ℝ) ≠ 0 := by exact_mod_cast (hp p h).ne_zero
  rw [mul_sub,mul_one,mul_div_cancel₀ _ hn]

end MersennePrimes
