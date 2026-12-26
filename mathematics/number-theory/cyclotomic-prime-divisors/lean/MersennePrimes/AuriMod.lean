module

public import MersennePrimes.AuriFactors
import Mathlib.Tactic

/-! Control the two signed factors by their residues modulo their own divisors. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

theorem auri_mod {σ : ℤ} (hs : σ^2 = 1) {n : ℕ} (hn : Odd n) (m : ℕ) :
    (auri σ n : ZMod m) = 2^n+1+(σ:ZMod m)*(ZMod.χ₈ n:ℤ)*2^((n+1)/2) := by
  simpa only [Int.coe_castRingHom,Int.cast_natCast,Int.cast_add,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat,Int.cast_one] using congrArg (Int.castRingHom (ZMod m)) (auri_cast hs hn)

theorem auri_pos {σ : ℤ} (hs : σ^2 = 1) {n : ℕ} (hn : Odd n) : 0 < auri σ n := by
  have hp : 0 < auri σ n * auri (-σ) n := by rw [auri_mul hs hn]; positivity
  exact Nat.pos_of_mul_pos_right hp

theorem auri_dvd {σ : ℤ} (hs : σ^2 = 1) {n : ℕ} (hn : Odd n) :
    auri σ n ∣ 4^n+1 := ⟨_,(auri_mul hs hn).symm⟩

theorem auri_root {σ : ℤ} (hs : σ^2 = 1) {n : ℕ} (hn : Odd n) :
    ((2:ZMod (auri σ n))^n)^2 = -1 := by
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr (auri_dvd hs hn)
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,
    show (4 : ZMod (auri σ n)) = 2^2 by norm_num,← pow_mul,mul_comm 2 n,pow_mul] at h
  exact eq_neg_of_add_eq_zero_left h

theorem auri_coprime {σ : ℤ} (hs : σ^2 = 1) {n : ℕ} (hn : Odd n) :
    (auri σ n).Coprime (auri (-σ) n) := by
  by_contra ht
  obtain ⟨p,hp,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp ht
  have hu := (ZMod.natCast_eq_zero_iff _ _).mpr ha
  have hv := (ZMod.natCast_eq_zero_iff _ _).mpr hb
  rw [auri_mod hs hn] at hu
  rw [auri_mod (by simpa using hs : (-σ)^2 = 1) hn,Int.cast_neg,neg_mul,neg_mul] at hv
  have h0 : ((2:ZMod p)^((n+1)/2+1)) = 0 := by
    have hh := congrArg (Int.castRingHom (ZMod p)) (auri_sign hs hn)
    simp only [Int.coe_castRingHom,Int.cast_pow,Int.cast_mul,Int.cast_one] at hh
    rw [pow_succ]
    linear_combination ((σ:ZMod p)*(ZMod.χ₈ n:ℤ))*(hu-hv) -
      2*(2:ZMod p)^((n+1)/2)*hh
  have hd : p ∣ 2^((n+1)/2+1) := (ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast h0)
  have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
  have hr := ha.trans (auri_dvd hs hn)
  rw [he] at hr
  have h4 : 2 ∣ 4^n := dvd_pow (by decide : 2 ∣ (4:ℕ)) (by obtain ⟨k,hk⟩ := hn; omega)
  omega

end MersennePrimes
