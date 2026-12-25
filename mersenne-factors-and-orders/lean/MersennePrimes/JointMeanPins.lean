module

public import MersennePrimes.JointMean
public import MersennePrimes.TotientMean
import Mathlib.Tactic

/-! The unconditional prefix mean for the screened estimates. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

theorem jointMean_pinned : JointMean := totient_correction_mean

end MersennePrimes
