module

public import MersennePrimes.JointSmall
public import MersennePrimes.JointPrice
import Mathlib.Tactic

/-! One uniform upper estimate for every positive index through a fixed power of x. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem jointScreened_uniform (hw : WeightedUpper) (hi : SiftEstimate)
    (hh : PrimeHarmonicEstimate) (hd : JointDensity) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, ∀ m : ℕ, 0 < m → (m:ℝ) ≤ jointDepth x →
      ((jointScreened m x).card:ℝ) ≤ L*(x/(log x)^2)*((jointRatio m)^2/(m:ℝ)^2) := by
  obtain ⟨A,hA,h₁⟩ := jointScreened_large hw hh hd
  obtain ⟨B,hB,h₂⟩ := jointScreened_small hi hh
  refine ⟨max A B,hA.trans_le (le_max_left _ _),?_⟩
  filter_upwards [h₁,h₂,eventually_gt_atTop 1] with x ha hb hx
  intro m hm hz
  have hx₀ := zero_lt_one.trans hx
  have hl := log_pos hx
  rcases lt_or_ge 2 m with h | h
  · exact (ha m h hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
  exact (hb m hm h).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))

end MersennePrimes
