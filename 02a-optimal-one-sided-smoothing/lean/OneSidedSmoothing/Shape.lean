module

public import OneSidedSmoothing.Interior

/-!
# The optimal density on its entire closed support
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

variable {p : ℝ → ℝ} {a r : ℝ}

theorem Window.trace_positive (hp : Window p) : PositiveProfile p (traceProfile p) := by
  refine ⟨hp,hp.profile_continuous,fun _ hx ↦ ?_⟩
  unfold traceProfile
  linarith [hp.margin hx]

def shape (p : ℝ → ℝ) (r : ℝ) := primitiveDensity p (traceProfile p) r

theorem Best.shape_edges (hp : Best p) (hr : 0 < r) :
    shape p r 0 = r⁻¹ / first p ∧ shape p r r = 0 :=
  hp.1.trace_positive.shape_edges hp.canonical hr

theorem Window.shape_derivative (hp : Window p) (r x : ℝ) :
    HasDerivAt (shape p r) (r⁻¹ * (-traceProfile p (r⁻¹*x) * r⁻¹ / first p)) x :=
  hp.trace_positive.shape_derivative r x

theorem Window.shape_C1 (hp : Window p) (r : ℝ) :
    ContDiff ℝ 1 (shape p r) :=
  hp.trace_positive.shape_C1 r

theorem Window.shape_slope_neg (hp : Window p) (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    deriv (shape p r) x < 0 :=
  hp.trace_positive.shape_slope_neg hr hx

theorem Window.shape_strict (hp : Window p) (hr : 0 < r) :
    StrictAntiOn (shape p r) (Icc 0 r) :=
  hp.trace_positive.shape_strict hr

theorem Best.shape_density (hp : Best p) (hr : 0 < r) :
    dilate r (law (smooth p)) = law ((Ioo 0 r).indicator (shape p r)) :=
  hp.1.trace_positive.shape_density hp.canonical hr

end MathPapers.OneSidedSmoothing
