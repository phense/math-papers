-- Modified in the Math Papers port to Lean 4.36. See vendor/openai-math/NOTICE.md.
module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.DigitCircuit
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Gain
public import OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.UnboundedGain
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FreeCost
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Digit
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Pulse
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Theorem

@[expose] public section

/-!
# Geometric side of the finite comparison

Here we integrate the digit theorem (pulse construction plus high-digit
upgrade) and the assembly theorem.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Primes

attribute [local instance] readKnowledge

/-- Digit theorem for the comparison with arbitrary cold plane prices. -/
theorem hasDigitCircuits {K : Type} [Field K] [NumberField K]
    (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    HasDigitCircuits Q sa H J :=
  Clock.digit Fan.splitting Resonance.pulse Q hq sa H J

/-- Geometric construction: any desired lower bound on gain can be
achieved by admissible examples at sufficiently large regular scales.
See `GainLowerBound` for the quantifiers. -/
theorem gainLowerBound : GainLowerBound := by
  intro K _ _ Q hq sa H J
  exact DigitSum.unboundedGain_of_digitCircuits (hasDigitCircuits Q hq sa H J)

end OAI.NumberTheory.ExtendedRiemannHypothesis
