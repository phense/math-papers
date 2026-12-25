module

public import MersennePrimes.SevenLevel
import Mathlib.Tactic

/-! Prime predecessors in an arbitrary fixed reduced residue class. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset ArithmeticFunction

@[expose] def predecessorPrimes (a M : ℕ) (X : ℝ) :=
  (Nat.primesLE ⌊X⌋₊).filter fun q ↦ q ≡ a [MOD M]

theorem progression_predecessor {a M d : ℕ} (ha : a.Coprime M) (hc : M.Coprime d) :
    ∃ r : ℕ, r.Coprime (M*d) ∧ ∀ q : ℕ, q ≡ r [MOD M*d] ↔ q ≡ a [MOD M] ∧ q ≡ 1 [MOD d] := by
  obtain ⟨r,h₁,h₂⟩ := Nat.chineseRemainder hc a 1
  refine ⟨r,?_,fun q ↦ ?_⟩
  · have hm : r.Coprime M := h₁.gcd_eq.trans ha
    have hd : r.Coprime d := h₂.gcd_eq.trans (Nat.coprime_one_left d)
    exact hm.mul_right hd
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
  exact ⟨fun h ↦ ⟨h.1.trans h₁,h.2.trans h₂⟩,fun h ↦ ⟨h.1.trans h₁.symm,h.2.trans h₂.symm⟩⟩

theorem progression_predecessor_sum (X : ℝ) {a M d r : ℕ}
    (h : ∀ q : ℕ, q ≡ r [MOD M*d] ↔ q ≡ a [MOD M] ∧ q ≡ 1 [MOD d]) :
    (∑ q ∈ predecessorPrimes a M X with d ∣ q-1, (1:ℝ)) =
      (Nat.primeCountingMod X (M*d) r : ℝ) := by
  rw [← residue_progression X r (M*d)]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext q
  simp only [predecessorPrimes,mem_filter,residue_dvd,h,and_assoc]
  refine and_congr_right fun hq ↦ and_congr_right fun _ ↦ ?_
  exact (Nat.modEq_iff_dvd' (Nat.mem_primesLE.mp hq).2.one_le).symm.trans Nat.ModEq.comm

theorem progression_predecessor_error {a M d : ℕ} (ha : a.Coprime M) (hm : 0 < M)
    (hd : 0 < d) (hc : M.Coprime d) {X : ℝ} (hx : 2 ≤ X) :
    |(∑ q ∈ predecessorPrimes a M X with d ∣ q-1, (1:ℝ)) -
      residueWeight d * (TauCeti.Real.logIntegral X/M.totient)| ≤ maxPiModError X (M*d) := by
  obtain ⟨r,hr,h⟩ := progression_predecessor ha hc
  have he : IsCoprime (r:ℤ) ((M*d:ℕ):ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact hr
  have hw : residueWeight d * (TauCeti.Real.logIntegral X/M.totient) =
      TauCeti.Real.logIntegral X/((M*d:ℕ).totient:ℝ) := by
    rw [residueWeight,Nat.totient_mul hc,Nat.cast_mul]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [progression_predecessor_sum X h,hw]
  exact abs_primeCountingMod_sub_logIntegral_le_maxPiModError hx le_rfl (Nat.mul_pos hm hd) he

end MersennePrimes
