module

public import MersennePrimes.AuriSize
import Mathlib.Tactic

/-! A signed part that is not a power supplies a prime distinct from the detected one. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

theorem another_prime_of_no_power {m q : ℕ} (hm : 1 < m)
    (h : ∀ j : ℕ, 0 < j → m ≠ q^j) :
    ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ r ≠ q := by
  by_contra! hno
  have hh := hno _ (Nat.minFac_prime hm.ne') (Nat.minFac_dvd m)
  have he : m.primeFactors = {q} := by
    ext p
    rw [mem_singleton,Nat.mem_primeFactors]
    refine ⟨fun hp ↦ hno p hp.1 hp.2.1,fun hp ↦ ?_⟩
    rw [hp,← hh]
    exact ⟨Nat.minFac_prime hm.ne',Nat.minFac_dvd _,by omega⟩
  have ha := Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)
  rw [he,prod_singleton] at ha
  have hp : 0 < m.factorization q := by
    by_contra! hle
    rw [show m.factorization q = 0 by omega,pow_zero] at ha
    omega
  exact h _ hp ha

theorem three_primes_of_no_powers {m a c q : ℕ} (ha : 1 < a) (hc : 1 < c)
    (hd : a.Coprime c) (he : a*c = m) (hq : q.Prime) (hq' : q ∣ m)
    (h1 : ∀ j : ℕ, 0 < j → a ≠ q^j) (h2 : ∀ j : ℕ, 0 < j → c ≠ q^j) :
    3 ≤ m.primeFactors.card := by
  obtain ⟨r,hr,hra,hrq⟩ := another_prime_of_no_power ha h1
  obtain ⟨s,hs,hsc,hsq⟩ := another_prime_of_no_power hc h2
  have hrs : r ≠ s := fun h ↦ hr.ne_one
    (Nat.eq_one_of_dvd_coprimes hd hra (h.symm ▸ hsc))
  have hm : m ≠ 0 := he ▸ (mul_ne_zero (by omega : a ≠ 0) (by omega : c ≠ 0))
  have hrm : r ∣ m := by rw [← he]; exact dvd_mul_of_dvd_left hra _
  have hsm : s ∣ m := by rw [← he]; exact dvd_mul_of_dvd_right hsc _
  have ht : ({r,s,q} : Finset ℕ) ⊆ m.primeFactors := by
    simp only [insert_subset_iff,singleton_subset_iff,Nat.mem_primeFactors]
    exact ⟨⟨hr,hrm,hm⟩,⟨hs,hsm,hm⟩,hq,hq',hm⟩
  simpa [hrs,hrq,hsq] using card_le_card ht

end MersennePrimes
