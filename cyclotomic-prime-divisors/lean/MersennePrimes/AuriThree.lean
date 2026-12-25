module

public import MersennePrimes.AuriInvert
import Mathlib.Tactic

/-! Modulo three the positive total is the negative of a quadratic character. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

theorem auri_three {n : ℕ} (hn : Odd n) :
    (auri 1 n : ZMod 3) = -((ZMod.χ₈' n : ℤ) : ZMod 3) := by
  have he := Nat.odd_iff.mp hn
  rw [auri_mod (by decide : (1:ℤ)^2 = 1) hn,show (2 : ZMod 3) = -1 by decide,
    hn.neg_one_pow,neg_add_cancel,zero_add,Int.cast_one,one_mul,
    ZMod.χ₈_nat_eq_if_mod_eight,ZMod.χ₈'_nat_eq_if_mod_eight,
    ite_eq_right (by omega : n%2 ≠ 0),ite_eq_right (by omega : n%2 ≠ 0)]
  have hh : n%8 = 1 ∨ n%8 = 3 ∨ n%8 = 5 ∨ n%8 = 7 := by omega
  rcases hh with hh | hh | hh | hh
  · rw [(show Odd ((n+1)/2) by rw [Nat.odd_iff]; omega).neg_one_pow,hh]
    decide
  · rw [(show Even ((n+1)/2) by rw [Nat.even_iff]; omega).neg_one_pow,hh]
    decide
  · rw [(show Odd ((n+1)/2) by rw [Nat.odd_iff]; omega).neg_one_pow,hh]
    decide
  · rw [(show Even ((n+1)/2) by rw [Nat.even_iff]; omega).neg_one_pow,hh]
    decide

theorem auri_character_unit {n : ℕ} (hn : Odd n) :
    IsUnit ((ZMod.χ₈' n : ℤ) : ZMod 3) := by
  rw [ZMod.χ₈'_nat_eq_if_mod_eight,
    ite_eq_right (by have := Nat.odd_iff.mp hn; omega : n%2 ≠ 0)]
  split <;> simp

theorem auriPart_prime_three {p m : ℕ} (hp : p.Prime) (ho : Odd p) (hm : Odd m)
    (hc : p.Coprime m) :
    (∏ d ∈ m.divisors, (auriPart 1 (p*d) : ZMod 3)) = (ZMod.χ₈' p:ℤ) := by
  have he := congrArg (Nat.cast : ℕ → ZMod 3) (auriPart_prime_prod
    (by decide : (1:ℤ)^2 = 1) hp ho hm hc)
  rw [Nat.cast_mul,Nat.cast_prod,auri_three hm,auri_three (ho.mul hm),
    Nat.cast_mul,map_mul,Int.cast_mul,← mul_neg] at he
  exact (auri_character_unit hm).neg.mul_right_cancel he

theorem auriPart_composite_three {n : ℕ} (hn : Odd n) (hs : Squarefree n) (hp : ¬ n.Prime)
    (h : 1 < n) : (auriPart 1 n : ZMod 3) = 1 := by
  have hl := Nat.minFac_prime h.ne'
  obtain ⟨m,hm⟩ := Nat.minFac_dvd n
  have hd : m ∣ n := ⟨n.minFac,by rw [mul_comm,← hm]⟩
  have hm0 := Nat.pos_of_dvd_of_pos hd (by omega : 0 < n)
  have hh : 1 < m := by
    by_contra! hle
    have he : n = n.minFac := by simpa only [show m = 1 by omega,mul_one] using hm
    exact hp (he.symm ▸ hl)
  have hc : n.minFac.Coprime m := Nat.coprime_of_squarefree_mul (hm ▸ hs)
  have ho := hn.of_dvd_nat (Nat.minFac_dvd n)
  conv_lhs => rw [hm]
  exact divisor_products_constant (fun d ↦ (auriPart 1 (n.minFac*d) : ZMod 3))
    hh (auri_character_unit ho) fun t ht ↦
      auriPart_prime_three hl ho (hn.of_dvd_nat (ht.trans hd)) (hc.of_dvd_right ht)

end MersennePrimes
