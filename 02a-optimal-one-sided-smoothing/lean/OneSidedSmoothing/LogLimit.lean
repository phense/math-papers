module

public import OneSidedSmoothing.Fatou

/-!
# The damping sequence and its limit
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace LogEnergy

def damping (n : ℕ) : ℝ := 1/(n+1 : ℝ)

theorem damping_pos (n : ℕ) : 0 < damping n := by unfold damping; positivity

theorem damping_le (n : ℕ) : damping n ≤ 1 := by
  rw [damping, div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)]
  simp

theorem damping_limit : Tendsto damping atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

end LogEnergy

end MathPapers.OneSidedSmoothing
