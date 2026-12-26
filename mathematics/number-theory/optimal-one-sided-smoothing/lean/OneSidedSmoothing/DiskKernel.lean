module

public import OneSidedSmoothing.LogLimit

/-!
# Radii approaching the unit circle
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace LogEnergy

def radius (n : ℕ) := 1 - damping n / 2

theorem radius_mem (n : ℕ) : radius n ∈ Ioo (0 : ℝ) 1 := by
  unfold radius
  constructor <;> linarith [damping_pos n,damping_le n]

theorem radius_limit : Tendsto radius atTop (𝓝 1) := by
  unfold radius
  simpa only [zero_div,sub_zero] using (damping_limit.div_const 2).const_sub 1

end LogEnergy

end MathPapers.OneSidedSmoothing
