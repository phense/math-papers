module

public import MersennePrimes.Order
import Mathlib.Tactic

/-! Coincidences of Mersenne residues at an odd prime. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

theorem two_ne_zero_at_prime {p : ℕ} (h : 2 < p) : (2 : ZMod p) ≠ 0 := by
  have hn : ((2:ℕ) : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) h
  simpa using hn

theorem prime_period_dvd {p : ℕ} (hp : p.Prime) (h : 2 < p) :
    orderOf (2 : ZMod p) ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  exact ZMod.orderOf_dvd_card_sub_one (two_ne_zero_at_prime h)

theorem mersenne_residue_iff {p a b : ℕ} (hp : p.Prime) (h : 2 < p) (h₁ : a ≤ b) :
    mersenne a ≡ mersenne b [MOD p] ↔ p ∣ mersenne (b-a) := by
  let : Fact p.Prime := ⟨hp⟩
  have hc : mersenne a ≡ mersenne b [MOD p] ↔ 2^a ≡ 2^b [MOD p] := by
    rw [← succ_mersenne a,← succ_mersenne b]
    exact ⟨fun hm ↦ hm.add_right 1, fun hm ↦ Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hm⟩
  rw [hc,← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,divisor_iff_pow]
  have hi : (2:ZMod p)^b = 2^a * 2^(b-a) := by rw [← pow_add,Nat.add_sub_of_le h₁]
  rw [hi]
  exact ⟨fun he ↦ mul_left_cancel₀ (pow_ne_zero _ (two_ne_zero_at_prime h))
    (he.symm.trans (mul_one _).symm),fun he ↦ by rw [he,mul_one]⟩

theorem earlier_one_iff {p q : ℕ} (hp : p.Prime) (h : 2 < p) (hq : 1 ≤ q) :
    mersenne q ≡ 1 [MOD p] ↔ orderOf (2 : ZMod p) ∣ q-1 := by
  have hi := mersenne_residue_iff hp h hq
  rw [show mersenne 1 = 1 by decide,divisor_iff_pow,← orderOf_dvd_iff_pow_eq_one] at hi
  exact ⟨fun he ↦ hi.mp he.symm,fun he ↦ (hi.mpr he).symm⟩

theorem earlier_factor_iff {p q : ℕ} (hp : p.Prime) (h : 2 < p) (hl : q ≤ p) :
    mersenne q ≡ 1 [MOD p] ↔ p ∣ mersenne (p-q) := by
  have hi := (earlier_one_iff hp h hp.one_le).mpr (prime_period_dvd hp h)
  rw [← mersenne_residue_iff hp h hl]
  exact ⟨fun he ↦ he.trans hi.symm,fun he ↦ he.trans hi⟩

end MersennePrimes
