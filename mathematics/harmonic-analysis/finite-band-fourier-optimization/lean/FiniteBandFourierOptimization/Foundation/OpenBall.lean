-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.OpenBall. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.RootPrice

/-!
# A table-free estimate throughout the open ball
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Causal

variable {Z : ℝ → ℂ} {b : ℝ}

theorem Input.majorant (h : Input Z b) (hb : b < 1) (x : ℝ) :
    2*π * back (residue Z) x + total Z/10 ≤ charge Z := by
  have hc := (h.center_pos hb).1.l1.norm
  have hs : Integrable (fun t ↦ (child (Z t)^2).re) := (h.child_square hb).1.l1.re
  have hr : Integrable (fun t ↦ (supplement (Z t)).re) := (h.supplement_pos hb).l1.re
  have hi : Integrable (fun t ↦ slope (Z t) (Z t) + 9/10*(child (Z t)^2).re) :=
    h.slope_int.add (hs.const_mul (9/10))
  have hh := integral_mono (hc.add (h.energy_int.div_const 10))
    (hi.add (hr.const_mul (3/2)))
    (fun t ↦ root_majorant (h.lt hb t))
  simp only [Pi.add_apply,integral_add hc (h.energy_int.div_const 10),
    integral_add hi (hr.const_mul (3/2)),
    integral_add h.slope_int (hs.const_mul (9/10)),integral_const_mul,integral_div,
    (h.child_square hb).1.mean_zero,(h.supplement_pos hb).mean_zero] at hh
  have he := (le_abs_self _).trans (back_bound (fun t ↦ center (Z t)) x)
  rw [← h.delete_reflection hb x,le_div_iff₀ (by positivity : 0 < 2*π)] at he
  unfold total charge
  linarith only [hh,he,mul_nonneg (by positivity : 0 ≤ 2*π) ((h.refund_pos hb).nn (-x))]

/-- Every conclusion is expressed in the original symbol. In particular
there will be no integrability assumption on its inverse square root. -/
structure Estimates (Z : ℝ → ℂ) : Prop where
  reserve : (∫ t, ‖Z t‖^2)/4 ≤ total Z
  low : 2*total Z ≤ charge Z
  high : charge Z ≤ 3*total Z
  lower : ∀ x ≥ 0, back (fun t ↦ Z t^2) x / 8 + back (fun t ↦ Z t*conj (Z t)) x / 4 ≤
    back (residue Z) x
  upper : ∀ x, 2*π * back (residue Z) x + total Z/10 ≤ charge Z

theorem Input.open_ball (h : Input Z b) (hb : b < 1) : Estimates Z :=
  ⟨h.reserve hb,h.charge_lb hb,h.charge_ub hb,fun _ ↦ h.lower hb,h.majorant hb⟩

end Causal

end MathPapers.FiniteBandFourierOptimization
