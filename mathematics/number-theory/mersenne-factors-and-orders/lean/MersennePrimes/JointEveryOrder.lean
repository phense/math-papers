module

public import MersennePrimes.JointOrders
import Mathlib.Tactic

/-! The prime-power order bound from the first prime, including the zero order at modulus two. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem jointOrder_all (hw : WeightedUpper) (hi : SiftEstimate)
    (hh : PrimeHarmonicEstimate) (hd : JointDensity) (ht : JointMean) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x →
      (((Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦
        (orderOf (2 : ZMod q)).primeFactors.card ≤ 1)).card:ℝ) ≤ B*(x/(log x)^2) := by
  obtain ⟨B,hB,h⟩ := jointOrder_count hw hi hh hd ht
  obtain ⟨Y,hY⟩ := eventually_atTop.mp h
  refine ⟨max B ((log Y)^2),hB.trans_le (le_max_left _ _),?_⟩
  intro x hx
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 < x := by linarith
  have hl := log_pos hx₁
  rcases le_total Y x with h₁ | h₁
  · exact (hY x h₁).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine (primeFilteredCount_bounds
    (fun q : ℕ ↦ (orderOf (2 : ZMod q)).primeFactors.card ≤ 1) hx₁).2.trans ?_
  have hu : (log x)^2 ≤ max B ((log Y)^2) :=
    (pow_le_pow_left₀ hl.le (log_le_log hx₀ h₁) _).trans (le_max_right _ _)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm x]
  exact mul_le_mul_of_nonneg_right hu hx₀.le

end MersennePrimes
