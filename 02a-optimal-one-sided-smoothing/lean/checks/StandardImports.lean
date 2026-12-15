import OneSidedSmoothing.Core
import Lean

open Lean

run_cmd do
  for m in [`VonKochPrimeError.Unconditional, `PaperLib.NumberTheory.LSeries.RiemannHypothesis,
            `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis] do
    if (← getEnv).header.moduleNames.contains m then
      throwError "Unexpected import in the conditional core: {m}"

#check MathPapers.OneSidedSmoothing.Entire.optimal_density

run_cmd do
  for m in (← getEnv).header.moduleNames do
    if [`OAI, `LindelofHypothesis, `VonKochPrimeError, `SmoothingResearch].any (·.isPrefixOf m) then
      throwError "The conditional core must be independent of the prime test: {m}"
