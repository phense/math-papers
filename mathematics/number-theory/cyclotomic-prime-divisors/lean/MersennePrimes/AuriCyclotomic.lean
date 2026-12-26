module

public import MersennePrimes.AuriProducts
public import PaperLib.NumberTheory.Cyclotomic.Evaluation
import Mathlib.Tactic

/-! Cyclotomic product for four to an odd power plus one. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

theorem dyadic_cyclotomic_prod {n : ℕ} (hn : Odd n) (k : ℕ) :
    (∏ i ∈ range (k+1), ∏ d ∈ n.divisors, Nat.cyclotomicEval (2^i*d) 2) =
      2^(2^k*n)-1 := by
  have hn0 : 0 < n := by obtain ⟨j,hj⟩ := hn; omega
  rw [← Nat.prod_cyclotomicEval_eq_pow_sub_one (by positivity : 0 < 2^k*n)
    (by decide : 1 ≤ (2:ℕ)),divisors_coprime_prod (by positivity) hn0.ne'
      (hn.coprime_two_left.pow_left k),Nat.prod_divisors_prime_pow Nat.prime_two]

theorem four_cyclotomic_prod {n : ℕ} (hn : Odd n) :
    (∏ d ∈ n.divisors, Nat.cyclotomicEval (4*d) 2) = 4^n+1 := by
  have hn0 : 0 < n := by obtain ⟨j,hj⟩ := hn; omega
  have he := dyadic_cyclotomic_prod hn 2
  rw [prod_range_succ, dyadic_cyclotomic_prod hn 1,pow_one,
    show (2:ℕ)^2 = 4 by decide] at he
  have hf : 2^(2*n) = 4^n := by rw [pow_mul]; rfl
  have hg : 2^(4*n) = (4^n)^2 := by rw [← hf,← pow_mul]; ring_nf
  rw [hg,hf] at he
  have hh : 1 < 4^n := one_lt_pow₀ (by decide) hn0.ne'
  refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4^n-1) (he.trans ?_)
  rw [Nat.sub_one_mul,Nat.mul_add,Nat.mul_one,← sq]
  omega

theorem four_cyclotomic_dvd {n : ℕ} (hn : Odd n) :
    Nat.cyclotomicEval (4*n) 2 ∣ 4^n+1 := by
  rw [← four_cyclotomic_prod hn]
  exact dvd_prod_of_mem _ (Nat.mem_divisors_self n (by obtain ⟨j,hj⟩ := hn; omega))

end MersennePrimes
