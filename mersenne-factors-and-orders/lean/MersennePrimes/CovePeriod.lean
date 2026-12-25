module

public import MersennePrimes.CoveGain
public import MersennePrimes.Order
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-! A finite period test for roughness using only first returns and prime divisors. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

@[expose] def covePeriod (B : ℕ) :=
  (range B.factorial).filter (fun n ↦ (mersenne n).Coprime B.factorial)

theorem covePeriod_order {q B : ℕ} (hq : q.Prime) (ho : Odd q) (hb : q ≤ B) :
    orderOf (2 : ZMod q) ∣ B.factorial := by
  have ht := hq.one_lt
  have hh : q ∣ mersenne (q-1) :=
    (Nat.modEq_iff_dvd' (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))).mp
      (Nat.ModEq.pow_card_sub_one_eq_one hq ho.coprime_two_left).symm
  exact (orderOf_dvd_iff_pow_eq_one.mpr (divisor_iff_pow.mp hh)).trans
    (Nat.dvd_factorial (by omega) (by omega))

theorem covePeriod_good {n d B : ℕ} (ht : 0 < n) (hd : d = B.factorial.gcd n)
    (hh : (mersenne d).Coprime B.factorial) : (mersenne n).Coprime B.factorial := by
  by_contra he
  obtain ⟨q,hq,hf,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp he
  have ho := (mersenne_odd.mpr ht.ne').of_dvd_nat hf
  have ha := covePeriod_order hq ho (hq.dvd_factorial.mp hb)
  have hc : orderOf (2 : ZMod q) ∣ d := hd.symm ▸
    Nat.dvd_gcd ha (orderOf_dvd_iff_pow_eq_one.mpr (divisor_iff_pow.mp hf))
  exact Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨q,hq,divisor_iff_pow.mpr (orderOf_dvd_iff_pow_eq_one.mp hc),hb⟩ hh

theorem covePeriod_prime {B p : ℕ} (hp : p ∈ coveSurvivors B) :
    (mersenne p).Coprime B.factorial := by
  by_contra hh
  obtain ⟨q,hq,hd,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  exact (coveSurvivors_mem.mp hp).2.2.not_ge ((Nat.minFac_le_of_dvd hq.two_le hd).trans
    (hq.dvd_factorial.mp hb))

end MersennePrimes
