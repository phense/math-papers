module

public import MersennePrimes.ResidueBox
import Mathlib.Tactic

/-! The residue class seven modulo eight and the divisors of a prime predecessor. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset ArithmeticFunction

@[expose] def sevenPrimes (X : ℝ) :=
  (Nat.primesLE ⌊X⌋₊).filter fun q ↦ q ≡ 7 [MOD 8]

theorem sevenCRT {d : ℕ} (hc : Nat.Coprime 8 d) :
    ∃ a : ℕ, a.Coprime (8*d) ∧ ∀ q : ℕ, q ≡ a [MOD 8*d] ↔ q ≡ 7 [MOD 8] ∧ q ≡ 1 [MOD d] := by
  obtain ⟨a,ha,hb⟩ := Nat.chineseRemainder hc 7 1
  refine ⟨a,?_,fun q ↦ ?_⟩
  · have h₁ : a.Coprime 8 := ha.gcd_eq.trans (by decide : Nat.gcd 7 8 = 1)
    have h₂ : a.Coprime d := hb.gcd_eq.trans (Nat.coprime_one_left d)
    exact h₁.mul_right h₂
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
  exact ⟨fun h ↦ ⟨h.1.trans ha,h.2.trans hb⟩,fun h ↦ ⟨h.1.trans ha.symm,h.2.trans hb.symm⟩⟩

theorem sevenProgression (X : ℝ) {d a : ℕ}
    (ha : ∀ q : ℕ, q ≡ a [MOD 8*d] ↔ q ≡ 7 [MOD 8] ∧ q ≡ 1 [MOD d]) :
    (∑ q ∈ sevenPrimes X with d ∣ q-1, (1:ℝ)) = (Nat.primeCountingMod X (8*d) a : ℝ) := by
  rw [← residue_progression X a (8*d)]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext q
  simp only [sevenPrimes,mem_filter,residue_dvd,ha,and_assoc]
  refine and_congr_right fun h ↦ and_congr_right fun _ ↦ ?_
  exact (Nat.modEq_iff_dvd' (Nat.mem_primesLE.mp h).2.one_le).symm.trans Nat.ModEq.comm

theorem sevenRemainder {X : ℝ} (hx : 2 ≤ X) {d : ℕ} (hd : 0 < d) (hc : Nat.Coprime 8 d) :
    |(∑ q ∈ sevenPrimes X with d ∣ q-1, (1:ℝ)) -
      residueWeight d * (TauCeti.Real.logIntegral X/4)| ≤ maxPiModError X (8*d) := by
  obtain ⟨a,hc',ha⟩ := sevenCRT hc
  have he : IsCoprime (a:ℤ) ((8*d:ℕ):ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact hc'
  have hw : residueWeight d * (TauCeti.Real.logIntegral X/4) =
      TauCeti.Real.logIntegral X/((8*d:ℕ).totient:ℝ) := by
    rw [residueWeight,Nat.totient_mul hc,show Nat.totient 8 = 4 by decide,Nat.cast_mul]
    push_cast
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [sevenProgression X ha,hw]
  exact abs_primeCountingMod_sub_logIntegral_le_maxPiModError hx le_rfl (Nat.mul_pos (by decide : 0 < 8) hd) he

end MersennePrimes
