module

public import MersennePrimes.AuriPositive
public import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

/-! A prime power on the negative side forces an exponent larger than the admissible size. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

theorem five_power_lower {q j b : ℕ} (h : q ≡ 5 [MOD 8]) (hj : 0 < j)
    (he : (q : ZMod (2^b))^j = 1) : 2^b ≤ 8*j := by
  change q%8 = 5%8 at h
  have hq : 1 < q := by omega
  have hj' : 0 < j*2 := by omega
  have hh : 1 < q^(j*2) := one_lt_pow₀ hq hj'.ne'
  have hv : q^(j*2) ≡ 1 [MOD 2^b] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,pow_mul,he,one_pow]
  have hd := (Nat.modEq_iff_dvd' hh.le).mp hv.symm
  have hb : b ≤ multiplicity 2 (q^(j*2)-1) :=
    (Nat.pow_dvd_iff_le_multiplicity Nat.prime_two.ne_one (by omega : q^(j*2)-1 ≠ 0)).mp hd
  have h₁ : multiplicity 2 (q+1) < 2 := by
    by_contra! ht
    have := (Nat.pow_dvd_iff_le_multiplicity Nat.prime_two.ne_one (by omega : q+1 ≠ 0)).mpr ht
    norm_num at this
    omega
  have h₂ : multiplicity 2 (q-1) < 3 := by
    by_contra! ht
    have := (Nat.pow_dvd_iff_le_multiplicity Nat.prime_two.ne_one (by omega : q-1 ≠ 0)).mpr ht
    norm_num at this
    omega
  have hl := Nat.multiplicity_pow_two_sub_one hq (by omega) hj'.ne' (even_two.mul_left _)
  have he' : b-2 ≤ multiplicity 2 (j*2) := by omega
  have hjb := Nat.le_of_dvd hj' ((Nat.pow_dvd_iff_le_multiplicity Nat.prime_two.ne_one hj'.ne').mpr he')
  calc
    _ ≤ 2^(b-2+2) := pow_le_pow_right₀ (by decide) (by omega)
    _ = 2^(b-2)*4 := by rw [pow_add,show (2:ℕ)^2 = 4 by decide]
    _ ≤ _ := by omega

end MersennePrimes
