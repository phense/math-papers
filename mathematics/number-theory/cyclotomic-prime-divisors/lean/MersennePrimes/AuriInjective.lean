module

public import MersennePrimes.AuriPositive
import Mathlib.Tactic

/-! For a fixed odd exponent the dyadic congruence admits at most one small base. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

theorem dyadic_odd_root {b j : ℕ} (hb : 0 < b) (hj : Odd j)
    {u : ZMod (2^b)} (hu : u^j = 1) : u = 1 := by
  have ht : u^(2^b).totient = 1 := by
    obtain ⟨v,hv⟩ := IsUnit.of_pow_eq_one hu hj.pos.ne'
    rw [← hv,← Units.val_pow_eq_pow_val,ZMod.pow_totient,Units.val_one]
  rw [Nat.totient_prime_pow Nat.prime_two hb,show 2-1 = (1:ℕ) by decide,mul_one] at ht
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (hj.coprime_two_right.pow_right (b-1)) (orderOf_dvd_iff_pow_eq_one.mpr hu)
    (orderOf_dvd_iff_pow_eq_one.mpr ht))

theorem dyadic_odd_unique {b j : ℕ} (hb : 0 < b) (hj : Odd j)
    {a c : ZMod (2^b)} (ha : a^j*5 = 1) (hc : c^j*5 = 1) : a = c := by
  let u := a*(c^(j-1)*5)
  have he : u*c = a := by
    rw [show u*c = a*(c^(j-1)*c*5) by unfold u; ring,
      ← pow_succ,Nat.sub_add_cancel hj.pos,hc,mul_one]
  have hu : u^j = 1 := by
    rw [← he,mul_pow,mul_assoc,hc,mul_one] at ha
    exact ha
  rwa [dyadic_odd_root hb hj hu,one_mul,eq_comm] at he

theorem five_power_unique {b j a c : ℕ} (hb : 0 < b) (hj : Odd j)
    (ha : a < 2^b) (hc : c < 2^b)
    (he : (a : ZMod (2^b))^j*5 = 1) (he' : (c : ZMod (2^b))^j*5 = 1) : a = c := by
  have h := (ZMod.natCast_eq_natCast_iff a c (2^b)).mp (dyadic_odd_unique hb hj he he')
  exact Nat.ModEq.eq_of_lt_of_lt h ha hc

@[expose] def fivePowerLoss (b N : ℕ) :=
  (Icc 1 N).biUnion fun j ↦
    (range (2^b)).filter fun q : ℕ ↦ Odd j ∧ (q : ZMod (2^b))^j*5 = 1

theorem fivePowerLoss_card {b : ℕ} (hb : 0 < b) (N : ℕ) :
    (fivePowerLoss b N).card ≤ N := by
  refine card_biUnion_le.trans ?_
  have h (j : ℕ) :
      ((range (2^b)).filter fun q : ℕ ↦ Odd j ∧ (q : ZMod (2^b))^j*5 = 1).card ≤ 1 := by
    refine card_le_one.mpr fun a ha c hc ↦ ?_
    obtain ⟨ha,hj,he⟩ := mem_filter.mp ha
    obtain ⟨hc,_,he'⟩ := mem_filter.mp hc
    exact five_power_unique hb hj (mem_range.mp ha) (mem_range.mp hc) he he'
  exact (sum_le_sum (s := Icc 1 N) (fun j _ ↦ h j)).trans_eq (by simp)

end MersennePrimes
