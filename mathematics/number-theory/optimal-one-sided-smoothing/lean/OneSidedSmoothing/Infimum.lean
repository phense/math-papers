module

public import OneSidedSmoothing.Center

/-!
# Taking the infimum over summable laws at each scale
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

/-- The excluded laws have infinite nonnegative spectral sum. -/
def budgets (u : ℝ) : Set ℝ :=
  {c | ∃ (μ : Measure ℝ) (a : ℝ), LawAt μ a ∧
    Summable (fee (amplitude μ) (scale u)) ∧ c = budget u (scale u) a μ}

def modelInf (u : ℝ) := sInf (budgets u)

variable {p : ℝ → ℝ} {S : ℝ → Set ℝ}

end Prime

end MathPapers.OneSidedSmoothing
