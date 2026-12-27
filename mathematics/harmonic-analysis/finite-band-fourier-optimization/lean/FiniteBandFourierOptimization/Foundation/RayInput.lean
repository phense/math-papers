-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.RayInput. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.ClosedBall

/-!
# Nonnegative square-integrable subprobability densities on a ray
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Causal

structure Ray (p : ℝ → ℝ) : Prop extends Both p where
  nn : ∀ x, 0 ≤ p x
  off : ∀ x < 0, p x = 0
  mass : (∫ x, p x) ≤ 1

variable {p v : ℝ → ℝ}

theorem Ray.finite (h : Ray p) : IsFiniteMeasure (law p) := by
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.l1 (ae_of_all _ h.nn)]
  exact ENNReal.ofReal_lt_top

theorem Ray.preserves (h : Ray p) : Keeps (hat p) := by
  have := h.finite
  have hs : ∀ᵐ x ∂law p, 0 ≤ x := by
    rw [law,ae_withDensity_iff' h.l1.aemeasurable.ennreal_ofReal]
    exact ae_of_all _ fun x hx ↦ by
      by_contra! hh
      simp [h.off _ hh] at hx
  have he : charFun (law p) = hat p := by
    funext t
    rw [charFun_apply_real,law,integral_withDensity_eq_integral_toReal_smul₀
      h.l1.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (h.nn _),hat,wave,Complex.real_smul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  rw [← he]
  exact Keeps.measure hs

theorem back_product (hp : Both p) (hv : Both v) (x : ℝ) :
    back (fun t ↦ hat p t * hat v t) x = ∫ y, p y * v (x-y) := by
  rw [back,hp.hat_convolution hv,← Complex.ofReal_mul,Complex.ofReal_re,
    mul_div_cancel_left₀ _ (by positivity : 2*π ≠ 0)]

theorem back_correlation (hp : Both p) (x : ℝ) :
    back (fun t ↦ hat p t * conj (hat p t)) x = ∫ y, p y * p (y-x) := by
  have he := back_product hp (hp.reflect 0) x
  simp only [hat_reflect,wave_zero,one_mul] at he
  simpa only [zero_sub,neg_sub] using he

theorem Ray.input (h : Ray p) : Input (hat p) 1 := by
  have hi : Integrable (fun t ↦ hat p t^2) := by
    simp only [sq];exact h.hat_two.integrable_mul h.hat_two
  refine ⟨(continuous_hat h.l1).measurable,fun t ↦ (hat_bound _ t).trans ?_,h.preserves,
    ⟨hi,fun x ↦ ?_,fun _ x hx ↦ ?_⟩,⟨h.hat_product h.toBoth,fun x ↦ ?_,fun h ↦ h.elim⟩⟩
  · simp only [abs_of_nonneg (h.nn _)]
    exact h.mass
  · simp only [sq,back_product h.toBoth h.toBoth]
    exact integral_nonneg fun _ ↦ mul_nonneg (h.nn _) (h.nn _)
  · simp only [sq,back_product h.toBoth h.toBoth]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_ne_zero] with y hy
    rcases lt_or_gt_of_ne hy with hh|hh
    · simp [h.off y hh]
    simp [h.off (x-y) (sub_neg.mpr (hx.trans_lt hh))]
  rw [back_correlation h.toBoth]
  exact integral_nonneg fun _ ↦ mul_nonneg (h.nn _) (h.nn _)

theorem Ray.bounds (h : Ray p) : Estimates (hat p) := h.input.closed_ball

theorem Ray.minorant (h : Ray p) {x : ℝ} (hx : 0 ≤ x) :
    (∫ y, p y * p (x-y))/8 + (∫ y, p y * p (y-x))/4 ≤ back (residue (hat p)) x := by
  have he := h.bounds.lower x hx
  simpa only [sq,back_product h.toBoth h.toBoth,back_correlation h.toBoth] using he

theorem of_window (h : Window p) : Ray p :=
  ⟨h.toBoth,h.nn,fun x hx ↦ h.off x fun hh ↦ (hx.not_ge hh.1.le),h.mass.le⟩

end Causal

end MathPapers.FiniteBandFourierOptimization
