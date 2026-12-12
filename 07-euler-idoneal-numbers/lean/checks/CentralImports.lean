import EulerIdonealNumbers.CentralList

/-! The sign-conditional classification uses the initial list check alone. -/

open Lean

run_cmd do
  for m in [`EulerIdonealNumbers.Sieve, `EulerIdonealNumbers.Comparison, `EulerIdonealNumbers.Core,
            `EulerIdonealNumbers.Analytic, `EulerIdonealNumbers.Unconditional,
            `Weinberger.Large, `Weinberger.Compute,
            `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis] do
    if (← getEnv).header.moduleNames.contains m then
      throwError "Unexpected import in the proof from quadratic signs: {m}"

#print axioms MathPapers.EulerIdonealNumbers.Central.completeness
