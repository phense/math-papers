import VonKochPrimeError.Core
import Lean

open Lean

run_cmd do
  for m in [`VonKochPrimeError.Unconditional, `PaperLib.NumberTheory.LSeries.RiemannHypothesis,
            `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis] do
    if (← getEnv).header.moduleNames.contains m then
      throwError "Unexpected import in the conditional core: {m}"

open MathPapers.VonKochPrimeError Real Asymptotics Filter

#check adaptive_bound
#check common_saving
#check signed_transfer

run_cmd do
  for m in (← getEnv).header.moduleNames do
    if [`OAI, `LindelofHypothesis, `VonKochPrimeError.PrimeTests].any (·.isPrefixOf m) then
      throwError "The conditional core must be independent of the prime test: {m}"
