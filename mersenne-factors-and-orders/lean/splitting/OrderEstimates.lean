import MersennePrimes.JointEndpointFull
import MersennePrimes.SilverFull
import Lean

#check MersennePrimes.jointBad_all_full
#print axioms MersennePrimes.jointBad_all_full
#check MersennePrimes.jointOrder_all_full
#print axioms MersennePrimes.jointOrder_all_full
#check MersennePrimes.silverGlobal_full
#print axioms MersennePrimes.silverGlobal_full
#check MersennePrimes.silverLaw_full
#print axioms MersennePrimes.silverLaw_full

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for n in [`MersennePrimes.jointBad_all_full,
            `MersennePrimes.jointOrder_all_full,
            `MersennePrimes.silverGlobal_full,
            `MersennePrimes.silverLaw_full] do
    for ax in ← collectAxioms n do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
