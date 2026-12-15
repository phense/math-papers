module

public import OneSidedSmoothing.Candidate

/-!
# The infimum over admissible prime costs
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

/-- Every dilation with divergent nonnegative sum has infinite cost
and does not enter the real-valued infimum. -/
def primeCosts (s u : ℝ) : Set ℝ :=
  {c | ∃ ν : Measure ℝ, Dilation s ν ∧ Summable (mellinFee ν) ∧ c = primeCost u ν}

def primeInf (s u : ℝ) := sInf (primeCosts s u)

variable {s : ℝ} {p : ℝ → ℝ}

end Prime

end MathPapers.OneSidedSmoothing
