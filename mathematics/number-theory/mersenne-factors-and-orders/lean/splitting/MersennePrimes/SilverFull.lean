import MersennePrimes.SilverLaw
import MersennePrimes.TidalFull

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology
open scoped Classical

theorem silverGlobal_full :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → 2*h ≤ jointSlice →
      ∀ᶠ N : ℕ in atTop, (∑ p ∈ N.primesLE, silverCharge p h) ≤ C*h*log N :=
  silverGlobal weightedUpper_full sift_from_artin harmonic_from_artin jointDensity_full
    jointMean_pinned

theorem silverLaw_full :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → 2*h ≤ jointSlice →
      ∀ᶠ N : ℕ in atTop,
        |silverTotal h N - (1+h)*log N| ≤ C*h^2*log N := by
  obtain ⟨_,_,he⟩ := tidalInput_full
  exact silverLaw weightedUpper_full sift_from_artin harmonic_from_artin jointDensity_full
    jointMean_pinned he

end MersennePrimes
