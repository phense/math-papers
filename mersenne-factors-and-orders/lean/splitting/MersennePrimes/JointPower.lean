module

public import MersennePrimes.JointReal
import Mathlib.Tactic

/-! The small-prime-factor bound, with one constant and one threshold for all nonnegative powers. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem jointBad_power (hw : WeightedUpper) (hi : SiftEstimate)
    (hh : PrimeHarmonicEstimate) (hd : JointDensity) (ht : JointMean) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, ∀ ε : ℝ, 0 ≤ ε →
      (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ ((mersenne p).minFac:ℝ) ≤
        (p:ℝ)^(1+ε))).card:ℝ) ≤ L*ε*(x/log x) := by
  obtain ⟨L,hL,h⟩ := jointBad_real hw hi hh hd ht
  refine ⟨L,hL,?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with x hs hx ε he
  have hx₀ := zero_lt_one.trans hx
  have hl := log_pos hx
  have hh := hs (x^ε) (one_le_rpow hx.le he)
  rw [Real.log_rpow hx₀] at hh
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hh.trans_eq (by field_simp))
  intro p h
  obtain ⟨hp,hu⟩ := mem_filter.mp h
  have hv := (Nat.le_floor_iff hx₀.le).mp (Nat.mem_primesLE.mp hp).1
  have hp₀ : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos
  rw [add_comm,Real.rpow_add_one hp₀.ne'] at hu
  exact mem_filter.mpr ⟨hp,hu.trans
    (mul_le_mul_of_nonneg_right (rpow_le_rpow hp₀.le hv he) hp₀.le)⟩

end MersennePrimes
