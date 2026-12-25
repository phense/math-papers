module

public import MersennePrimes.RoughPrimePower
import Mathlib.Tactic

/-! Coprimality with the index identifies every prime factor by its exact order. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem mersenne_coprime_dvd {m n : ℕ} (h : n.Coprime (mersenne n)) (hd : m ∣ n) :
    m.Coprime (mersenne m) :=
  (h.of_dvd_left hd).of_dvd_right (Nat.pow_sub_one_dvd_pow_sub_one 2 hd)

theorem cyclotomic_coprime {n : ℕ} (h : n.Coprime (mersenne n)) :
    n.Coprime (Nat.cyclotomicEval n 2) :=
  h.of_dvd_right (Nat.cyclotomicEval_dvd_pow_sub_one dvd_rfl (by decide : 1 ≤ (2:ℕ)))

theorem cyclotomic_primitive {n p : ℕ} (hn : 0 < n) (h : n.Coprime (mersenne n))
    (hp : p.Prime) (hd : p ∣ Nat.cyclotomicEval n 2) : Nat.IsZsigmondyPrime 2 n p := by
  by_contra he
  have hh := Nat.dvd_of_prime_dvd_cyclotomicEval_of_not_isZsigmondyPrime
    (by decide : 1 < (2:ℕ)) hn.ne' hp hd he
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes (cyclotomic_coprime h) hh hd)

theorem cyclotomic_layer {n : ℕ} (hn : 0 < n) (h : n.Coprime (mersenne n)) :
    (Nat.cyclotomicEval n 2).primeFactors = primitiveLayer n := by
  ext p
  constructor
  · intro hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hz := cyclotomic_primitive hn h hp hd
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hz.dvd,(mersenne_pos.mpr hn).ne'⟩,
      by simpa only [Nat.cast_ofNat] using hz.orderOf_eq⟩
  · intro hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,
      primitiveLayer_cyclotomic hn hp,Nat.cyclotomicEval_ne_zero (by decide : 1 < (2:ℕ))⟩

theorem cyclotomic_distinct_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hc : m.Coprime (mersenne m)) (hd : n.Coprime (mersenne n)) (hne : m ≠ n) :
    (Nat.cyclotomicEval m 2).Coprime (Nat.cyclotomicEval n 2) := by
  by_contra h
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact hne ((cyclotomic_primitive hm hc hp h₁).orderOf_eq.symm.trans
    (cyclotomic_primitive hn hd hp h₂).orderOf_eq)

end MersennePrimes
