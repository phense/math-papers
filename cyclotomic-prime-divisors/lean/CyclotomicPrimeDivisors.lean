import checks.focused.CyclotomicUpgrade61
import checks.focused.Rank2SubgroupArtinDichotomy5001
import Lean

/- The article uses the following declarations. Reject any additional axiom. -/
#check MersennePrimes.CyclotomicUpgrade61.primitive_classes_count_sixtyOneHundredths
#print axioms MersennePrimes.CyclotomicUpgrade61.primitive_classes_count_sixtyOneHundredths
#check MersennePrimes.ChenCyclotomicP2.chen_primes_mod_eight_lower
#print axioms MersennePrimes.ChenCyclotomicP2.chen_primes_mod_eight_lower
#check MersennePrimes.ChenCyclotomicP2.chen_mersenne_semiprime_dichotomy
#print axioms MersennePrimes.ChenCyclotomicP2.chen_mersenne_semiprime_dichotomy
#check MersennePrimes.ChenAurifeuilleanP2.chen_primes_mod_32_lower
#print axioms MersennePrimes.ChenAurifeuilleanP2.chen_primes_mod_32_lower
#check MersennePrimes.ChenArtinDichotomy5001.chen_cyclotomic_p2_gt_sqrt
#print axioms MersennePrimes.ChenArtinDichotomy5001.chen_cyclotomic_p2_gt_sqrt
#check MersennePrimes.ChenArtinDichotomy5001.chen_aurifeuillean_p2_gt_sqrt
#print axioms MersennePrimes.ChenArtinDichotomy5001.chen_aurifeuillean_p2_gt_sqrt
#check MersennePrimes.ChenArtinDichotomy5001.chen_index2_artin_or_mersenne_composite_5001
#print axioms MersennePrimes.ChenArtinDichotomy5001.chen_index2_artin_or_mersenne_composite_5001
#check MersennePrimes.ChenArtinDichotomy5001.chen_full_artin_or_auri_composite_5001
#print axioms MersennePrimes.ChenArtinDichotomy5001.chen_full_artin_or_auri_composite_5001
#check MersennePrimes.Rank2Artin.rank2_artin_or_gcd_two_three_5001
#print axioms MersennePrimes.Rank2Artin.rank2_artin_or_gcd_two_three_5001

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for n in [`MersennePrimes.CyclotomicUpgrade61.primitive_classes_count_sixtyOneHundredths,
            `MersennePrimes.ChenCyclotomicP2.chen_primes_mod_eight_lower,
            `MersennePrimes.ChenCyclotomicP2.chen_mersenne_semiprime_dichotomy,
            `MersennePrimes.ChenAurifeuilleanP2.chen_primes_mod_32_lower,
            `MersennePrimes.ChenArtinDichotomy5001.chen_cyclotomic_p2_gt_sqrt,
            `MersennePrimes.ChenArtinDichotomy5001.chen_aurifeuillean_p2_gt_sqrt,
            `MersennePrimes.ChenArtinDichotomy5001.chen_index2_artin_or_mersenne_composite_5001,
            `MersennePrimes.ChenArtinDichotomy5001.chen_full_artin_or_auri_composite_5001,
            `MersennePrimes.Rank2Artin.rank2_artin_or_gcd_two_three_5001] do
    for ax in ← collectAxioms n do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
