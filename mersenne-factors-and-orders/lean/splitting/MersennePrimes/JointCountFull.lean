import MersennePrimes.JointMain
import MersennePrimes.WeightedBlock
import MersennePrimes.IntegerInputs
import MersennePrimes.JointCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
namespace MersennePrimes
open scoped Classical NumberField
open Real Finset Filter Topology

theorem jointScreened_full :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, ∀ m : ℕ, 0 < m → (m:ℝ) ≤ jointDepth x →
      ((jointScreened m x).card:ℝ) ≤ L*(x/(log x)^2)*((jointRatio m)^2/(m:ℝ)^2) :=
  jointScreened_uniform weightedUpper_full sift_from_artin harmonic_from_artin jointDensity_full

end MersennePrimes
