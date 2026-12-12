import EulerIdonealNumbers.Analytic
import EulerIdonealNumbers.Quasi
import EulerIdonealNumbers.Exceptional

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
#print axioms MathPapers.EulerIdonealNumbers.Central.ideal_identity
#print axioms MathPapers.EulerIdonealNumbers.Central.principal_genus
#print axioms MathPapers.EulerIdonealNumbers.Central.principal_genus_with_value
#print axioms MathPapers.EulerIdonealNumbers.Central.sharp_bounds_of_sign
#print axioms MathPapers.EulerIdonealNumbers.Central.field_bound
#print axioms MathPapers.EulerIdonealNumbers.Central.zero_of_counterexample
#print axioms MathPapers.EulerIdonealNumbers.Central.signs_balance
#print axioms MathPapers.EulerIdonealNumbers.Central.center_of_sign_at
#print axioms MathPapers.EulerIdonealNumbers.Central.negative_at_eleven_twelfths
#print axioms MathPapers.EulerIdonealNumbers.Central.class_lower_of_sign
#print axioms MathPapers.EulerIdonealNumbers.Central.zero_near_one
#print axioms MathPapers.EulerIdonealNumbers.Central.exceptional_zero
