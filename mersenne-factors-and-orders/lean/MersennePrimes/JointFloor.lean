module

public import MersennePrimes.JointCover
import Mathlib.Tactic

/-! A factor below Tp forces both T at least three halves and multiplier at most floor T. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

theorem joint_minFac_scale {p : ℕ} (hp : p.Prime) :
    3*p ≤ 2*(mersenne p).minFac := by
  have hh := joint_minFac hp
  have hq := Nat.prime_of_mem_primeFactors hh
  obtain ⟨hm,hl,he⟩ := cofactorIndex_eq hp hh
  rcases hp.eq_two_or_odd with h | h
  · omega
  have hs : 2 ≤ cofactorIndex p (mersenne p).minFac := by
    by_contra! h'
    rw [show cofactorIndex p (mersenne p).minFac = 1 by omega,mul_one] at he
    have hp₂ := hp.two_le
    have := hq.eq_two_or_odd
    omega
  have := Nat.mul_le_mul_left p hs
  omega

theorem joint_minFac_lower {p : ℕ} (hp : p.Prime) {T : ℝ}
    (ht : ((mersenne p).minFac:ℝ) ≤ T*p) : 3/2 ≤ T := by
  have hh : (3:ℝ)*p ≤ 2*(mersenne p).minFac := by exact_mod_cast joint_minFac_scale hp
  apply (mul_le_mul_iff_left₀ (by exact_mod_cast hp.pos : 0 < (p:ℝ))).mp
  linarith

theorem joint_minFac_floor {p : ℕ} (hp : p.Prime) {T : ℝ}
    (ht : ((mersenne p).minFac:ℝ) ≤ T*p) : jointBad ⌊T⌋₊ p := by
  obtain ⟨_,_,he⟩ := cofactorIndex_eq hp (joint_minFac hp)
  have hc : (cofactorIndex p (mersenne p).minFac:ℝ) ≤ T := by
    apply (mul_le_mul_iff_left₀ (by exact_mod_cast hp.pos : 0 < (p:ℝ))).mp
    rw [mul_comm _ (p:ℝ)]
    exact le_trans (by exact_mod_cast
      (show p*cofactorIndex p (mersenne p).minFac ≤ (mersenne p).minFac by omega)) ht
  unfold jointBad
  rw [mul_comm ⌊T⌋₊]
  exact he.symm.le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_floor hc)) _)

end MersennePrimes
