module

public import OneSidedSmoothing.SquarePrimitive
public import OneSidedSmoothing.WindowDecay

/-!
# Measurability of the error
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Regularity

variable {p : ℝ → ℝ}

theorem error_measurable (hp : Window p) : Measurable (errorTerm p) := by
  have hh := continuous_hat hp.l1
  unfold errorTerm Cubic.remainder
  fun_prop

end Regularity

end MathPapers.OneSidedSmoothing
