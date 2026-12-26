module

public import PaperLib.NumberTheory.Sieve.AdmissibleBetaSieve
import Mathlib.Tactic

/-! A common sieve dimension for one forbidden reduced class at each odd prime. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

@[expose] def residueWeight (d : ℕ) := 1/(d.totient:ℝ)

theorem residueWeight_prime {p : ℕ} (hp : p.Prime) :
    residueWeight p = 1/((p:ℝ)-1) := by
  rw [residueWeight,Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one]

theorem residue_dimension {P : ℕ} (h : ∀ p ∈ P.primeFactors, 3 ≤ p) :
    P.IsOneSidedSieveDimension residueWeight 3 (exp (3*(30/log 2 + 1/2)+0)) := by
  apply Nat.isOneSidedSieveDimension_of_inv_one_sub_le (by norm_num) le_rfl
  · refine ⟨by norm_num [residueWeight],fun a b _ _ h ↦ ?_⟩
    rw [residueWeight,residueWeight,residueWeight,Nat.totient_mul h,Nat.cast_mul,
      div_mul_div_comm,one_mul]
  · intro p hp
    have hh : (3:ℝ) ≤ p := by exact_mod_cast h p hp
    have h1 : 0 < (p:ℝ)-1 := by linarith
    rw [residueWeight_prime (Nat.prime_of_mem_primeFactors hp)]
    exact ⟨by positivity,(div_lt_one h1).mpr (by linarith)⟩
  intro p hp
  have hh : (3:ℝ) ≤ p := by exact_mod_cast h p hp
  have h0 : (0:ℝ) < p := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 < (p:ℝ)-1-1 := by linarith
  rw [residueWeight_prime (Nat.prime_of_mem_primeFactors hp),zero_div,add_zero,
    one_sub_div h1.ne',inv_div]
  field_simp
  nlinarith

end MersennePrimes
