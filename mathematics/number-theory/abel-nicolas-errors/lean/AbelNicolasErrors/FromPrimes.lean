-- SPDX-License-Identifier: CC-BY-4.0
module

public import AbelNicolasErrors.Results
import VonKochPrimeError.PrimeTests

/-! # Substitution of the published prime test -/

public theorem MathPapers.AbelNicolas.FromPrimes.results : MathPapers.AbelNicolas.Results :=
  MathPapers.AbelNicolas.results_of_rh MathPapers.VonKochPrimeError.rh_from_prime_sums
