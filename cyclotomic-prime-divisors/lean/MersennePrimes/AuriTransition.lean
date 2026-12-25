module

public import MersennePrimes.AuriMod
import Mathlib.Tactic

/-! A fourth root of unity controls the character when an odd index is multiplied. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

theorem auri_fourth {R : Type*} [CommRing R] {u : R} (h : u^2 = -1)
    (j : ℕ) : u^j = u^(j%4) := by
  have hh : u^4 = 1 := by rw [show (4:ℕ) = 2*2 by decide,pow_mul,h]; norm_num
  conv_lhs => rw [← Nat.mod_add_div j 4, pow_add, pow_mul, hh, one_pow, mul_one]

theorem auri_twist {R : Type*} [CommRing R] {u : R} (h : u^2 = -1) (j : ℕ) :
    u^(2*j+1)+1 = (ZMod.χ₈ ((2*j+1:ℕ):ZMod 8):ℤ)*u^j*(u+1) := by
  rw [auri_fourth h (2*j+1),auri_fourth h j,ZMod.χ₈_nat_eq_if_mod_eight,
    ite_eq_right (by omega : (2*j+1)%2 ≠ 0)]
  have he : j%4 = 0 ∨ j%4 = 1 ∨ j%4 = 2 ∨ j%4 = 3 := by omega
  have h3 : u^3 = -u := by rw [show (3:ℕ) = 2+1 by decide,pow_succ,h,neg_one_mul]
  rcases he with he | he | he | he
  · rw [he,show (2*j+1)%4 = 1 by omega,ite_eq_left (by omega)]
    simp
  · rw [he,show (2*j+1)%4 = 3 by omega,ite_eq_right (by omega),h3]
    push_cast
    linear_combination h
  · rw [he,show (2*j+1)%4 = 1 by omega,ite_eq_right (by omega),h]
    simp
  · rw [he,show (2*j+1)%4 = 3 by omega,ite_eq_left (by omega),h3]
    push_cast
    linear_combination h

end MersennePrimes
