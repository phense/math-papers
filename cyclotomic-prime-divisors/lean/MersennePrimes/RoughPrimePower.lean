module

public import MersennePrimes.RoughMinus
import Mathlib.Tactic

/-! No single prime below the binary congruence threshold can support the entire cyclotomic value. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem power_minus_odd {b e q : ℕ} (hb : 2 ≤ b) (h : (q : ZMod (2^b))^e = -1) :
    Odd e := by
  rcases Nat.even_or_odd e with he|he
  · have hd : 4 ∣ 2^b := pow_dvd_pow 2 hb
    let f := ZMod.castHom hd (ZMod 4)
    have hh := congrArg f h
    obtain ⟨k,hk⟩ := he
    rw [map_pow,map_neg,map_one,hk,← mul_two, pow_mul] at hh
    exact False.elim ((by decide : ∀ a : ZMod 4, a^2 ≠ -1) _ hh)
  exact he

theorem power_minus_dvd {b e q : ℕ} (hb : 2 ≤ b) (h : (q : ZMod (2^b))^e = -1) :
    2^b ∣ q+1 := by
  have he := power_minus_odd hb h
  let a := -(q : ZMod (2^b))
  have ha : a^e = 1 := by rw [show a = -(q : ZMod (2^b)) from rfl,he.neg_pow,h,neg_neg]
  have hu : a^(2^b).totient = 1 := by
    obtain ⟨u,hu⟩ := IsUnit.of_pow_eq_one ha (by obtain ⟨k,hk⟩ := he; omega)
    rw [← hu,← Units.val_pow_eq_pow_val,ZMod.pow_totient,Units.val_one]
  rw [Nat.totient_prime_pow Nat.prime_two (by omega : 0 < b),show 2-1 = (1:ℕ) by decide,
    mul_one] at hu
  have hv := Nat.eq_one_of_dvd_coprimes (he.coprime_two_right.pow_right (b-1))
    (orderOf_dvd_iff_pow_eq_one.mpr ha) (orderOf_dvd_iff_pow_eq_one.mpr hu)
  have heq : -(q : ZMod (2^b)) = 1 := orderOf_eq_one_iff.mp hv
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,← eq_neg_iff_add_eq_zero]
  exact neg_eq_iff_eq_neg.mp heq

theorem small_prime_second {N b q : ℕ} (hN : 0 < N) (hb : 2 ≤ b)
    (hq : q.Prime) (hd : q ∣ N) (hu : q+1 < 2^b)
    (h : (N : ZMod (2^b)) = -1) :
    ∃ r : ℕ, r.Prime ∧ r ∣ N ∧ r ≠ q := by
  by_contra! hno
  have he : N.primeFactors = {q} := by
    ext p
    rw [mem_singleton,Nat.mem_primeFactors]
    exact ⟨fun h ↦ hno p h.1 h.2.1,by rintro rfl; exact ⟨hq,hd,hN.ne'⟩⟩
  have hpow := Nat.prod_primeFactors_pow_factorization hN.ne'
  rw [he,prod_singleton] at hpow
  rw [hpow,Nat.cast_pow] at h
  exact hu.not_ge (Nat.le_of_dvd (by omega) (power_minus_dvd hb h))

end MersennePrimes
