module

public import OneSidedSmoothing.Shape
public import OneSidedSmoothing.LimitLaw

/-!
# A single statement of the half-line extremum and the endpoint identities
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

variable {p : ℝ → ℝ} {a r : ℝ}

theorem Best.shape_slopes (hp : Best p) (hr : 0 < r) :
    r * deriv (shape p r) r ^ 2 + 2 * shape p r 0 * deriv (shape p r) 0 = 0 ∧
    deriv (shape p r) r < deriv (shape p r) 0 := by
  rw [(hp.1.shape_derivative r r).deriv,(hp.1.shape_derivative r 0).deriv,
    inv_mul_cancel₀ hr.ne',mul_zero,(hp.shape_edges hr).1]
  have hd := hp.1.first_pos
  constructor
  · field_simp
    linarith [hp.endpoints.2.1]
  · have hh := hp.endpoints.2.2.2.2
    exact mul_lt_mul_of_pos_left
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (neg_lt_neg hh)
        (inv_pos.mpr hr)) hd) (inv_pos.mpr hr)

theorem Best.shape_height (hp : Best p) (ha : 0 < a) :
    shape p (a / first (smooth p)) 0 = 2/(π*a) := by
  have hm := hp.1.smooth_window.first_pos
  rw [(hp.shape_edges (div_pos ha hm)).1, inv_div,div_right_comm,hp.height,div_div]

/-- An intrinsic shape statement. Values and derivatives at each end
refer to the smooth extension from within the support. -/
def OptimalShape (g : ℝ → ℝ) (r a : ℝ) : Prop :=
  0 < r ∧ ContDiff ℝ 1 g ∧ StrictAntiOn g (Icc 0 r) ∧
  g 0 = 2/(π*a) ∧ g r = 0 ∧ (∀ x ∈ Ico 0 r, 0 < g x) ∧
  (∀ x ∈ Icc 0 r, deriv g x < 0) ∧ deriv g r < deriv g 0 ∧
  r * deriv g r ^ 2 + 2 * g 0 * deriv g 0 = 0

theorem Best.optimal_shape (hp : Best p) (ha : 0 < a) :
    OptimalShape (shape p (a / first (smooth p))) (a / first (smooth p)) a := by
  have hr := div_pos ha hp.1.smooth_window.first_pos
  have he := (hp.shape_edges hr).2
  have hs := hp.1.shape_strict hr
  refine ⟨hr,hp.1.shape_C1 _,hs,hp.shape_height ha,he,fun x hx ↦ ?_,
    fun _ hx ↦ hp.1.shape_slope_neg hr hx.1,(hp.shape_slopes hr).2,(hp.shape_slopes hr).1⟩
  exact he ▸ hs (Ico_subset_Icc_self hx) (right_mem_Icc.mpr hr.le) hx.2

end MathPapers.OneSidedSmoothing
