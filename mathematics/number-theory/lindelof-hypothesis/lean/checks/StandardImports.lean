import LindelofHypothesis

open Lean MathPapers.LindelofHypothesis

run_cmd do
  for m in [`PaperLib.NumberTheory.LSeries.RiemannHypothesis,
            `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis,
            `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Theorem,
            `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Select.Statement,
            `OAI.NumberTheory.ExtendedRiemannHypothesis.CriticalLine] do
    if (← getEnv).header.moduleNames.contains m then
      throwError "Unexpected import in the proof of Lindelöf: {m}"

example : ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t →
      ‖riemannZeta ((1 : ℂ) / 2 + (t : ℂ) * Complex.I)‖ ≤ C * t ^ ε :=
  lindelofHypothesis_iff_exists_bound.mp lindelof
