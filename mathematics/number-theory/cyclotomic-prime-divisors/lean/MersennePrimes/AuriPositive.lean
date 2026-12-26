module

public import MersennePrimes.AuriThree
public import MersennePrimes.AuriEight
import Mathlib.Tactic

/-! An equality with a power on the positive side would require an exceptional prime index. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

theorem auriPart_prime_character {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    (auriPart 1 p : ZMod 3) = (ZMod.χ₈' p:ℤ) := by
  simpa only [Nat.divisors_one,prod_singleton,mul_one] using
    auriPart_prime_three hp ho (by decide : Odd (1:ℕ)) (Nat.coprime_one_right _)

theorem auriPart_odd_power {n q j : ℕ} (hn : Odd n) (hs : Squarefree n)
    (hr : auriRough 3 n) (hq : q ≡ 5 [MOD 8]) (he : auriPart 1 n = q^j) :
    Odd j := by
  have hh := auriPart_eight hn hs hr
  rw [he,Nat.cast_pow,(ZMod.natCast_eq_natCast_iff q 5 8).mpr hq,Nat.cast_ofNat] at hh
  rcases Nat.even_or_odd j with ⟨k,hk⟩|hj
  · rw [hk,← two_mul,pow_mul,show (5:ZMod 8)^2 = 1 by decide,one_pow] at hh
    exact False.elim ((by decide : (1:ZMod 8) ≠ 5) hh)
  exact hj

theorem auriPart_positive_exception {n q j : ℕ} (hn : Odd n) (hn' : 1 < n)
    (hs : Squarefree n) (hr : auriRough 3 n)
    (h8 : q ≡ 5 [MOD 8]) (h3 : q ≡ 2 [MOD 3]) (he : auriPart 1 n = q^j) :
    Odd j ∧ n.Prime ∧ n%8 ≠ 1 ∧ n%8 ≠ 3 := by
  have hj := auriPart_odd_power hn hs hr h8 he
  have hne : (auriPart 1 n : ZMod 3) ≠ 1 := by
    rw [he,Nat.cast_pow,(ZMod.natCast_eq_natCast_iff q 2 3).mpr h3,
      Nat.cast_ofNat,show (2:ZMod 3) = -1 by decide,hj.neg_one_pow]
    decide
  have hp : n.Prime := by
    by_contra h
    exact hne (auriPart_composite_three hn hs h hn')
  rw [auriPart_prime_character hp hn,ZMod.χ₈'_nat_eq_if_mod_eight,
    ite_eq_right (by have := Nat.odd_iff.mp hn; omega : n%2 ≠ 0)] at hne
  refine ⟨hj,hp,not_or.mp (fun h ↦ hne ?_)⟩
  rw [ite_eq_left h,Int.cast_one]

end MersennePrimes
