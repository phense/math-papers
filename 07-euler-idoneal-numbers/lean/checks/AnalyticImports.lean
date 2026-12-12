import EulerIdonealNumbers.Analytic
import EulerIdonealNumbers.Theta

/-! Check the analytic arguments in isolation from the finite verification and GRH pillar. -/

open Lean

run_cmd do
  for m in [`EulerIdonealNumbers.Sieve, `EulerIdonealNumbers.List, `EulerIdonealNumbers.Comparison,
            `Weinberger.Large, `Weinberger.Compute,
            `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis] do
    if (← getEnv).header.moduleNames.contains m then
      throwError "Unexpected import in the analytic proof: {m}"

#print axioms MathPapers.EulerIdonealNumbers.not_idoneal_of_ge_fourth_power
#print axioms MathPapers.EulerIdonealNumbers.Central.positive_of_counterexample
#print axioms MathPapers.EulerIdonealNumbers.Central.exclusion
