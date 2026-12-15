import OneSidedSmoothing
import Lean

run_cmd do
  for m in (← Lean.getEnv).header.moduleNames do
    if [`SmoothingResearch, `PaperLib.NumberTheory.LSeries.RiemannHypothesis,
        `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis].any (·.isPrefixOf m) then
      throwError "Unexpected module in the default build: {m}"

#check MathPapers.OneSidedSmoothing.optimal_smoothing
#print axioms MathPapers.OneSidedSmoothing.optimal_smoothing

open MathPapers.VonKochPrimeError (rh_from_prime_sums signed_transfer)

#check rh_from_prime_sums
#print axioms rh_from_prime_sums
#check MathPapers.VonKochPrimeError.Single.power_residual
#print axioms MathPapers.VonKochPrimeError.Single.power_residual
#check signed_transfer
#print axioms signed_transfer
#check MathPapers.OneSidedSmoothing.FromPaper02.count
#print axioms MathPapers.OneSidedSmoothing.FromPaper02.count
#check MathPapers.OneSidedSmoothing.FromPaper02.scaled_square_error
#print axioms MathPapers.OneSidedSmoothing.FromPaper02.scaled_square_error
#check MathPapers.OneSidedSmoothing.FromPaper02.quantitative_count
#print axioms MathPapers.OneSidedSmoothing.FromPaper02.quantitative_count
#check MathPapers.OneSidedSmoothing.FromPaper02.second_from_shape
#print axioms MathPapers.OneSidedSmoothing.FromPaper02.second_from_shape
#check MathPapers.OneSidedSmoothing.FromPaper02.exact_second_cost
#print axioms MathPapers.OneSidedSmoothing.FromPaper02.exact_second_cost
#check MathPapers.OneSidedSmoothing.FromPaper02.exact_second_bounds
#print axioms MathPapers.OneSidedSmoothing.FromPaper02.exact_second_bounds
