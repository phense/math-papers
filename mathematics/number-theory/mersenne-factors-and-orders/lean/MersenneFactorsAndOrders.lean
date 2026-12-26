import checks.focused.ShortOrders
import checks.focused.MersenneOmegaAndInverseArtin
import checks.focused.MersenneOmegaMod24
import MersennePrimes.RootOptimize
import MersennePrimes.SilverLaw
import MersennePrimes.JointEndpointPinned
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Lean

namespace MersennePrimes
open Real Finset Filter
open scoped Classical

theorem weightedFactors (hd : JointDensity) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → 2*h ≤ jointSlice →
      ∀ᶠ N : ℕ in atTop, (∑ p ∈ N.primesLE, silverCharge p h) ≤ C*h*log N :=
  silverGlobal weightedUpper_pinned siftEstimate_pinned primeHarmonic_pinned hd jointMean_pinned

theorem weightedLoss (hd : JointDensity) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → 2*h ≤ jointSlice →
      ∀ᶠ N : ℕ in atTop,
        |silverTotal h N - (1+h)*log N| ≤ C*h^2*log N := by
  have ht : TidalInput 7 := by
    intro n hn
    simpa only [Nat.floor_natCast] using
      EulerProduct.abs_sum_primesLE_log_div_sub_log_le (by exact_mod_cast hn : (2:ℝ) ≤ n)
  exact silverLaw weightedUpper_pinned siftEstimate_pinned primeHarmonic_pinned hd jointMean_pinned ht

end MersennePrimes

/- The article uses the following declarations. Reject any additional axiom. -/
#check MersennePrimes.jointBad_all_pinned
#print axioms MersennePrimes.jointBad_all_pinned
#check MersennePrimes.jointOrder_all_pinned
#print axioms MersennePrimes.jointOrder_all_pinned
#check MersennePrimes.weightedFactors
#print axioms MersennePrimes.weightedFactors
#check MersennePrimes.weightedLoss
#print axioms MersennePrimes.weightedLoss
#check MersennePrimes.primeFactors_second_order
#print axioms MersennePrimes.primeFactors_second_order
#check MersennePrimes.TwoSamplesBridge.inverse_artin_spectral_gap_real
#print axioms MersennePrimes.TwoSamplesBridge.inverse_artin_spectral_gap_real
#check MersennePrimes.Round16Struct.narrow_strip_prime_order
#print axioms MersennePrimes.Round16Struct.narrow_strip_prime_order
#check MersennePrimes.Round16Struct.inverse_artin_fermat_iff
#print axioms MersennePrimes.Round16Struct.inverse_artin_fermat_iff
#check MersennePrimes.Round16Struct.mersenne_omega_factorial_bound
#print axioms MersennePrimes.Round16Struct.mersenne_omega_factorial_bound
#check MersennePrimes.Round18B.mersenne_omega_mod24_bound
#print axioms MersennePrimes.Round18B.mersenne_omega_mod24_bound

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for n in [`MersennePrimes.jointBad_all_pinned,
            `MersennePrimes.jointOrder_all_pinned,
            `MersennePrimes.weightedFactors,
            `MersennePrimes.weightedLoss,
            `MersennePrimes.primeFactors_second_order,
            `MersennePrimes.TwoSamplesBridge.inverse_artin_spectral_gap_real,
            `MersennePrimes.Round16Struct.narrow_strip_prime_order,
            `MersennePrimes.Round16Struct.inverse_artin_fermat_iff,
            `MersennePrimes.Round16Struct.mersenne_omega_factorial_bound,
            `MersennePrimes.Round18B.mersenne_omega_mod24_bound] do
    for ax in ← collectAxioms n do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
