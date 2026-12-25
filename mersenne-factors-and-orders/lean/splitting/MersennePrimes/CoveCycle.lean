module

public import MersennePrimes.CoveLimit
import Mathlib.Tactic

/-! Periodicity of the roughness event, including zero and the right endpoint. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

@[expose] def coveFlag (B n : ℕ) : ℝ :=
  if (mersenne n).Coprime B.factorial then 1 else 0

theorem coveCycle_down {n d B : ℕ} (h : (mersenne n).Coprime B.factorial)
    (hd : d ∣ n) : (mersenne d).Coprime B.factorial := by
  by_contra he
  obtain ⟨q,hq,hf,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp he
  have hh : orderOf (2 : ZMod q) ∣ d :=
    orderOf_dvd_iff_pow_eq_one.mpr (divisor_iff_pow.mp hf)
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,divisor_iff_pow.mpr
    (orderOf_dvd_iff_pow_eq_one.mp (hh.trans hd)),hb⟩ h

theorem coveCycle_gcd {B : ℕ} (hb : 3 ≤ B) (n : ℕ) :
    (mersenne n).Coprime B.factorial ↔
      (mersenne (B.factorial.gcd n)).Coprime B.factorial := by
  refine ⟨fun h ↦ coveCycle_down h (Nat.gcd_dvd_right _ _),?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · rw [Nat.gcd_zero_right]
    intro h
    have hh := coveCycle_down h
      (Nat.dvd_factorial (by decide : 0 < 2) (by omega))
    exact False.elim (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨3,by decide,by decide,Nat.dvd_factorial (by decide) hb⟩ hh)
  exact covePeriod_good hn rfl

theorem coveCycle {B : ℕ} (hb : 3 ≤ B) : Periodic (coveFlag B) B.factorial := by
  intro n
  have hh : (mersenne (n+B.factorial)).Coprime B.factorial ↔
      (mersenne n).Coprime B.factorial := by
    rw [coveCycle_gcd hb (n+B.factorial),Nat.gcd_add_self_right,← coveCycle_gcd hb n]
  simp only [coveFlag,hh]

end MersennePrimes
