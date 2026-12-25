module

public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Tactic

/-! Signed Aurifeuillean factors of four to an odd power plus one. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

@[expose] def auri (σ : ℤ) (n : ℕ) :=
  ((2:ℤ)^n+1+σ*ZMod.χ₈ n*2^((n+1)/2)).toNat

theorem auri_sign {σ : ℤ} (hs : σ^2 = 1) {n : ℕ} (hn : Odd n) :
    (σ*ZMod.χ₈ n)^2 = 1 := by
  rw [mul_pow,hs,one_mul,ZMod.χ₈_nat_eq_if_mod_eight,
    ite_eq_right (by have := Nat.odd_iff.mp hn; omega : n%2 ≠ 0)]
  split <;> norm_num

theorem auri_half {n : ℕ} (hn : Odd n) : (2:ℤ)^((n+1)/2) ≤ 2^n :=
  pow_le_pow_right₀ (by norm_num) (by obtain ⟨k,hk⟩ := hn; omega)

theorem auri_cast {σ : ℤ} (hs : σ^2 = 1) {n : ℕ} (hn : Odd n) :
    (auri σ n : ℤ) = 2^n+1+σ*ZMod.χ₈ n*2^((n+1)/2) := by
  apply Int.toNat_of_nonneg
  rcases sq_eq_one_iff.mp (auri_sign hs hn) with h | h <;> rw [h] <;> linarith [auri_half hn,
    show (0:ℤ) < 2^((n+1)/2) by positivity]

theorem auri_mul {σ : ℤ} (hs : σ^2 = 1) {n : ℕ} (hn : Odd n) :
    auri σ n * auri (-σ) n = 4^n+1 := by
  have he : ((2:ℤ)^((n+1)/2))^2 = 2^n*2 := by
    rw [← pow_mul,show (n+1)/2*2 = n+1 by obtain ⟨k,hk⟩ := hn; omega,pow_succ]
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_mul,auri_cast hs hn,auri_cast (by simpa using hs : (-σ)^2 = 1) hn,
    neg_mul,neg_mul,← sub_eq_add_neg,← sq_sub_sq, mul_pow,auri_sign hs hn,he]
  push_cast
  rw [show (4:ℤ) = 2^2 by norm_num,← pow_mul,mul_comm 2 n,pow_mul]
  ring

theorem auri_le {σ : ℤ} (hs : σ^2 = 1) {n : ℕ} (hn : Odd n) :
    auri σ n ≤ 2^(n+2) := by
  apply Int.ofNat_le.mp
  rw [auri_cast hs hn,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  have hp : (1:ℤ) ≤ 2^n := one_le_pow₀ (by norm_num)
  rcases sq_eq_one_iff.mp (auri_sign hs hn) with h | h <;> rw [h] <;>
    linarith [auri_half hn,show (0:ℤ) < 2^((n+1)/2) by positivity]

end MersennePrimes
