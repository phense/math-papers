-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.RootPrice. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.CausalResidue

/-!
# Two-sided energy control of the directional price
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Causal

variable {Z : ℝ → ℂ} {b : ℝ}

theorem Input.energy_int (h : Input Z b) : Integrable (fun t ↦ energy (Z t)) := by
  have hm := h.meas
  refine h.norm_int.mono' (by apply Measurable.aestronglyMeasurable;unfold energy;fun_prop)
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (energy_nonneg _)]
  exact energy_le _

theorem Input.slope_int (h : Input Z b) : Integrable (fun t ↦ slope (Z t) (Z t)) := by
  have hm := h.meas
  refine (h.norm_int.const_mul 2).mono' (by
    apply Measurable.aestronglyMeasurable;unfold slope;fun_prop) (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs,sq,← mul_assoc]
  exact slope_bound _ _

theorem Input.total_root (h : Input Z b) (hb : b < 1) :
    total Z = ∫ t, ‖child (Z t)‖^2 := by
  have hi : Integrable (fun t ↦ ‖child (Z t)‖^2) := by
    simpa only [norm_pow] using (h.child_square hb).1.l1.norm
  have hc : Integrable (fun t ↦ (child (Z t)^2).re) := (h.child_square hb).1.l1.re
  simp only [total,energy_root,integral_sub hi hc,
    (h.child_square hb).1.mean_zero,sub_zero]

theorem mass_at_zero {F : ℝ → ℂ} (hi : Integrable (fun t ↦ F t*conj (F t))) :
    2*π * back (fun t ↦ F t*conj (F t)) 0 = ∫ t, ‖F t‖^2 := by
  rw [back_zero hi]
  simp only [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem Input.reserve (h : Input Z b) (hb : b < 1) : (∫ t, ‖Z t‖^2)/4 ≤ total Z := by
  rw [h.total_root hb,← mass_at_zero h.autocorr.l1,← mass_at_zero (h.child_norm hb).1.l1,
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((h.child_norm hb).2 0) (by positivity)

theorem Input.charge_eq (h : Input Z b) (hb : b < 1) :
    charge Z = total Z + 2*π * back (residue Z) 0 := by
  have hr : Integrable (fun t ↦ (residue Z t).re) := (h.residue_int hb).re
  rw [back_zero (h.residue_int hb),total,charge,← integral_add h.energy_int hr]
  exact integral_congr_ae (ae_of_all _ fun t ↦ slope_remainder _)

theorem Input.charge_lb (h : Input Z b) (hb : b < 1) : 2*total Z ≤ charge Z := by
  have he := h.delete_reflection hb 0
  rw [neg_zero,(h.refund_pos hb).left trivial _ le_rfl,add_zero] at he
  have hm := (h.center_pos hb).2 0
  rw [h.square.left trivial _ le_rfl,zero_div,zero_add] at hm
  rw [h.charge_eq hb,h.total_root hb,← mass_at_zero (h.child_norm hb).1.l1,he]
  linarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*π)]

theorem charge_point {z : ℂ} (hz : ‖z‖ < 1) :
    slope z z ≤ energy z + 2*‖child z‖^2 := by
  have he := congrArg Complex.re (centered hz)
  rw [Complex.add_re,Complex.conj_re,refund,Complex.add_re,Complex.div_ofNat_re,center,
    Complex.add_re,Complex.div_ofNat_re,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.re_ofReal_mul,Complex.conj_re,supplement_re hz] at he
  obtain ⟨hr,_,_,_⟩ := root_sector hz
  have hu : ‖child z‖^2 * (factor z).re -
      ((root z).re + (root z).re / ‖root z‖^2 - 2) ≤ 2*‖child z‖^2 := by
    rw [factor,Complex.inv_re,Complex.normSq_eq_norm_sq,child_sq]
    field_simp
    nlinarith only [sq_nonneg (‖root z‖^2-(root z).re)]
  rw [slope_remainder];linarith only [he,hu]

theorem Input.charge_ub (h : Input Z b) (hb : b < 1) : charge Z ≤ 3*total Z := by
  have hi : Integrable (fun t ↦ ‖child (Z t)‖^2) := by
    simpa only [norm_pow] using (h.child_square hb).1.l1.norm
  have hh := integral_mono h.slope_int (h.energy_int.add (hi.const_mul 2))
    (fun t ↦ charge_point (h.lt hb t))
  simp only [Pi.add_apply,integral_add h.energy_int (hi.const_mul 2),integral_const_mul,
    ← h.total_root hb] at hh
  unfold charge total at *
  linarith only [hh]

end Causal

end MathPapers.FiniteBandFourierOptimization
