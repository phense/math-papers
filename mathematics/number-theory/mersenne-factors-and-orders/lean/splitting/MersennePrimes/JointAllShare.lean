module

public import MersennePrimes.JointEvery
import Mathlib.Tactic

/-! The prime-exponent least-factor estimate with an absolute constant for every x at least two. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem jointBad_all (hw : WeightedUpper) (hi : SiftEstimate)
    (hh : PrimeHarmonicEstimate) (hd : JointDensity) (ht : JointMean) :
    ∃ L : ℝ, 0 < L ∧ ∀ x : ℝ, 2 ≤ x → ∀ ε : ℝ, 0 ≤ ε →
      (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ ((mersenne p).minFac:ℝ) ≤
        (p:ℝ)^(1+ε))).card:ℝ) ≤ L*ε*(⌊x⌋₊.primeCounting:ℝ) := by
  obtain ⟨B,hB,h⟩ := jointBad_scale_share hw hi hh hd ht
  refine ⟨B,hB,?_⟩
  intro x hx ε he
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 < x := by linarith
  have hl := log_pos hx₁
  have hh := h x hx (x^ε) (one_le_rpow hx₁.le he)
  rw [Real.log_rpow hx₀] at hh
  apply (mul_le_mul_iff_left₀ hl).mp
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) hl.le)
    (hh.trans_eq (by ring))
  intro p h
  obtain ⟨hp,hu⟩ := mem_filter.mp h
  have hv := (Nat.le_floor_iff hx₀.le).mp (Nat.mem_primesLE.mp hp).1
  have hp₀ : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos
  rw [add_comm,Real.rpow_add_one hp₀.ne'] at hu
  exact mem_filter.mpr ⟨hp,hu.trans
    (mul_le_mul_of_nonneg_right (rpow_le_rpow hp₀.le hv he) hp₀.le)⟩

end MersennePrimes
