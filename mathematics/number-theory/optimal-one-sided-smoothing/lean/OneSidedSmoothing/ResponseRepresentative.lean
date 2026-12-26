module

public import OneSidedSmoothing.GreenMoments

/-!
# The Fourier representative
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {v : ℝ → ℝ} {x : ℝ}

def representative (v : ℝ → ℝ) := back (hat v)

end Response

end MathPapers.OneSidedSmoothing
