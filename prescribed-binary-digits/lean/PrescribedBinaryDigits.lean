import checks.focused.LinearBitRealization
import Lean

/- The article uses the following declarations. Reject any additional axiom. -/
#check MersennePrimes.ShortIntervalLinnik.effective_shortInterval_linnik
#print axioms MersennePrimes.ShortIntervalLinnik.effective_shortInterval_linnik
#check MersennePrimes.LinearBitRealization.linear_bit_prime_supply
#print axioms MersennePrimes.LinearBitRealization.linear_bit_prime_supply
#check MersennePrimes.LinearBitRealization.linear_bit_omega2_realization
#print axioms MersennePrimes.LinearBitRealization.linear_bit_omega2_realization
#check MersennePrimes.LinearBitRealization.linear_bit_omega3_realization
#print axioms MersennePrimes.LinearBitRealization.linear_bit_omega3_realization
#check MersennePrimes.LinearBitRealization.linear_bit_variable_omega_realization
#print axioms MersennePrimes.LinearBitRealization.linear_bit_variable_omega_realization

#check MersennePrimes.CompositeRealization.exact_mersenne_order_top_bit_forces_eq
#print axioms MersennePrimes.CompositeRealization.exact_mersenne_order_top_bit_forces_eq
#check MersennePrimes.CompositeRealization.composite_bit_budget_le
#print axioms MersennePrimes.CompositeRealization.composite_bit_budget_le

#check MersennePrimes.example41
#print axioms MersennePrimes.example41

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for n in [`MersennePrimes.ShortIntervalLinnik.effective_shortInterval_linnik,
            `MersennePrimes.LinearBitRealization.linear_bit_prime_supply,
            `MersennePrimes.LinearBitRealization.linear_bit_omega2_realization,
            `MersennePrimes.LinearBitRealization.linear_bit_omega3_realization,
            `MersennePrimes.LinearBitRealization.linear_bit_variable_omega_realization,
            `MersennePrimes.CompositeRealization.exact_mersenne_order_top_bit_forces_eq,
            `MersennePrimes.CompositeRealization.composite_bit_budget_le,
            `MersennePrimes.example41] do
    for ax in ← collectAxioms n do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
