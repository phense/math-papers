import SignedAbelRemainder
import Lean

open Lean

set_option pp.privateNames true
set_option pp.maxSteps 1000000
set_option pp.deepTerms true

run_cmd do
  for m in (← getEnv).header.moduleNames do
    if [`AbelResearch, `PaperLib.NumberTheory.LSeries.RiemannHypothesis,
        `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis].any (·.isPrefixOf m) then
      throwError "Unexpected import in the arithmetic application {m}"

#check MathPapers.VonKochPrimeError.rh_from_prime_sums
#print axioms MathPapers.VonKochPrimeError.rh_from_prime_sums
#check MathPapers.LindelofHypothesis.averaged_prime_test
#print axioms MathPapers.LindelofHypothesis.averaged_prime_test
#check MathPapers.VonKochPrimeError.defect_eq
#print axioms MathPapers.VonKochPrimeError.defect_eq
#check MathPapers.VonKochPrimeError.right_defect
#print axioms MathPapers.VonKochPrimeError.right_defect
#check MathPapers.VonKochPrimeError.Single.primitive_wave
#print axioms MathPapers.VonKochPrimeError.Single.primitive_wave
#check MathPapers.VonKochPrimeError.Single.zero_square_mass
#print axioms MathPapers.VonKochPrimeError.Single.zero_square_mass
#check PaperLib.LSeries.chebyshev_psi1_explicit_formula
#print axioms PaperLib.LSeries.chebyshev_psi1_explicit_formula
#check MathPapers.SignedAbel.FromPrimes.counting
#print axioms MathPapers.SignedAbel.FromPrimes.counting
#check MathPapers.SignedAbel.FromPrimes.weighted_orders
#print axioms MathPapers.SignedAbel.FromPrimes.weighted_orders
#check MathPapers.SignedAbel.FromPrimes.first_pair
#print axioms MathPapers.SignedAbel.FromPrimes.first_pair
#check MathPapers.SignedAbel.FromPrimes.finite_family
#print axioms MathPapers.SignedAbel.FromPrimes.finite_family
#check MathPapers.SignedAbel.FromPrimes.moments
#print axioms MathPapers.SignedAbel.FromPrimes.moments
