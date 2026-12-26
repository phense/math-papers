import SignedAbelRemainder.Core
import Lean

open Lean

run_cmd do
  for m in [`VonKochPrimeError.Unconditional, `PaperLib.NumberTheory.LSeries.RiemannHypothesis,
            `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis] do
    if (← getEnv).header.moduleNames.contains m then
      throwError "Unexpected import in the conditional core: {m}"

open MathPapers.SignedAbel

#check D_two
#check Z_series
#check corrected_limit

run_cmd do
  for m in (← getEnv).header.moduleNames do
    if (`LindelofHypothesis).isPrefixOf m then
      unless [`LindelofHypothesis.DiskLog, `LindelofHypothesis.ZetaDisk,
              `LindelofHypothesis.HorizontalLog, `LindelofHypothesis.NearbyLindelof,
              `LindelofHypothesis.VisibleZero, `LindelofHypothesis.ZetaPrimeResidue,
              `LindelofHypothesis.RationalPrimeSeries, `LindelofHypothesis.PrimeSample].contains m do
        throwError "Unexpected Paper 01 dependency: {m}"
    if [`AbelResearch, `OAI, `VonKochPrimeError.PrimeTests, `VonKochPrimeError.FromPrimes,
        `VonKochPrimeError.Rate, `SignedAbelRemainder.FromPrimes].any (·.isPrefixOf m) then
      throwError "The conditional core must be independent of the prime test: {m}"

#check expansion
#check defect_expansion
#check first_terms
#check profile_rate
#check weight_invariance
#check fourth_weighted
#check fourth_root
#print axioms fourth_root
#print axioms defect_expansion
#print axioms weight_invariance
#check finite_cut_fails
#check resonance
#check pair_law
#check joint_law
#check joint_mean
#print axioms finite_cut_fails
#print axioms resonance
#print axioms joint_law
#print axioms joint_mean
#check joint_support
#check joint_clusters
#check joint_returns
#check joint_extrema
#check active_extrema
#check joint_expectation
#check joint_covariance
#check joint_variance
#check covariance_criterion
#check pair_support_constraint
#check pair_support_strict
#check pair_cubic_pos
#check pair_dependent
#print axioms joint_clusters
#print axioms active_extrema
#print axioms covariance_criterion
#print axioms joint_variance
#print axioms pair_support_strict
#print axioms pair_dependent
#check cube_cut_fails
#check drift_diverges
#check drift_converges
#check positive_definite
#check active_iff
#check unbiased_active
#check squarefree_sign
#print axioms cube_cut_fails
#print axioms drift_diverges
#print axioms positive_definite
#print axioms squarefree_sign
#check D_integral
#check I_integral
#check Z_integral
#print axioms D_integral
#print axioms I_integral
#print axioms Z_integral
