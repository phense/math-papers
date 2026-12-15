module

public import OneSidedSmoothing.Center

/-!
# Two elementary bounds for the center
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {p : ℝ → ℝ} {μ ν : Measure ℝ} {a b d u ε : ℝ}

theorem center_half (p : ℝ → ℝ) :
    ∀ᶠ u in atTop, center p u ≤ u^2/2 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (center_quadratic p).eventually (gt_mem_nhds (by norm_num : (1:ℝ)/4 < 1/2))] with u hu hc
  linarith [(div_lt_iff₀ (by positivity : 0 < u^2)).mp hc]

theorem center_plus_u (p : ℝ → ℝ) :
    ∀ᶠ u in atTop, center p u + u ≤ u^2 := by
  filter_upwards [eventually_ge_atTop (2 : ℝ),center_half p] with u hu hc
  nlinarith

end Prime

end MathPapers.OneSidedSmoothing
