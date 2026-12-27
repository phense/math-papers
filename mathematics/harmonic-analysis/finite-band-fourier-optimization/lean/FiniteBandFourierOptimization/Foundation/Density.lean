-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.Density. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Square

/-!
# Probability densities on the unit interval
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

/-- We choose representatives with exact support and positivity conditions.
All integrals and Fourier transforms only depend on the class modulo null sets. -/
structure Window (p : ℝ → ℝ) : Prop extends Both p where
  nn : ∀ x, 0 ≤ p x
  off : ∀ x, x ∉ Ioo (0 : ℝ) 1 → p x = 0
  mass : (∫ x, p x) = 1

def law (p : ℝ → ℝ) : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
def first (p : ℝ → ℝ) : ℝ := ∫ x, x * p x

variable {p : ℝ → ℝ}

theorem Window.prob (h : Window p) : IsProbabilityMeasure (law p) := by
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.l1 (ae_of_all _ h.nn), h.mass, ENNReal.ofReal_one]

theorem Window.support (h : Window p) : ∀ᵐ x ∂law p, x ∈ Ioo (0 : ℝ) 1 := by
  rw [law, ae_withDensity_iff' h.l1.aemeasurable.ennreal_ofReal]
  exact ae_of_all _ fun x hx ↦ by
    by_contra hn
    simp [h.off x hn] at hx

theorem Window.integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Window p) (g : ℝ → E) : (∫ x, g x ∂law p) = ∫ x, p x • g x := by
  rw [law, integral_withDensity_eq_integral_toReal_smul₀ h.l1.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.nn _)]

theorem Window.integral_real (h : Window p) (g : ℝ → ℝ) :
    (∫ x, g x ∂law p) = ∫ x, p x * g x := h.integral g

theorem Window.char (h : Window p) : charFun (law p) = hat p := by
  funext t
  rw [charFun_apply_real, h.integral, hat]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [wave, Complex.real_smul]; exact mul_comm _ _)

theorem Window.hat_le (h : Window p) (t : ℝ) : ‖hat p t‖ ≤ 1 := by
  have := h.prob
  rw [← h.char]
  exact norm_charFun_le_one t

theorem Window.at_first (h : Window p) : LawAt (law p) (first p) := by
  have := h.prob
  refine ⟨h.prob, h.support.mono fun _ hx ↦ hx.1.le, ?_, ?_⟩
  · exact Integrable.of_bound measurable_id.aestronglyMeasurable 1
      (h.support.mono fun x hx ↦ by simp only [id_eq, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2.le)
  · rw [h.integral_real, first]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)

theorem Window.first_pos (h : Window p) : 0 < first p := by
  have := h.prob
  have hs : 0 ≤ᵐ[law p] id := h.at_first.2.1
  have hi := h.at_first.2.2.1
  have hz : (∫ x, id x ∂law p) ≠ 0 := by
    intro he
    have hh := (integral_eq_zero_iff_of_nonneg_ae hs hi).mp he
    obtain ⟨x, hx, ht⟩ := (h.support.and hh).exists
    exact hx.1.ne' ht
  rw [← h.at_first.2.2.2]
  exact lt_of_le_of_ne (integral_nonneg_of_ae hs) hz.symm

def flat : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))

theorem flat_window : Window flat := by
  have hi : Integrable flat :=
    (integrableOn_const (C := (1 : ℝ)) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (s := Ioo (0 : ℝ) 1)).integrable_indicator measurableSet_Ioo
  refine ⟨⟨hi, ?_⟩, ?_, fun _ hx ↦ indicator_of_notMem hx _, ?_⟩
  · rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
    exact hi.congr (ae_of_all _ fun x ↦ by simp [flat, Set.indicator])
  · intro x; simp [flat, Set.indicator]; split <;> simp
  · simp [flat, integral_indicator measurableSet_Ioo, volume_real_Ioo]

/-- The nonzero character cannot be identically one on a set of positive measure. -/
theorem Window.hat_ne_one (h : Window p) {t : ℝ} (ht : t ≠ 0) : hat p t ≠ 1 := by
  have := h.prob
  have hv : Integrable (wave t) (law p) :=
    Integrable.of_bound (by unfold wave; fun_prop) 1 (ae_of_all _ fun _ ↦ by simp)
  have hc : Integrable (fun x ↦ 1 - (wave t x).re) (law p) :=
    (integrable_const (1 : ℝ)).sub hv.re
  have hn : 0 ≤ (fun x ↦ 1 - (wave t x).re) :=
    fun x ↦ sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (wave_norm t x))
  intro he
  have hi : (∫ x, 1 - (wave t x).re ∂law p) = 0 := by
    have hu : (∫ x, wave t x ∂law p) = 1 := (charFun_apply_real t).symm.trans
      ((congrFun h.char t).trans he)
    rw [integral_sub (integrable_const _) (show Integrable (fun x ↦ (wave t x).re) _ from hv.re),
      show (∫ x, (wave t x).re ∂law p) = (∫ x, wave t x ∂law p).re from integral_re hv, hu]
    simp
  have heq := (integral_eq_zero_iff_of_nonneg hn hc).mp hi
  let S := Set.range (fun n : ℤ ↦ (n : ℝ) * (2*π) / t)
  have hzero : (law p) S = 0 :=
    withDensity_absolutelyContinuous _ _ ((Set.countable_range _).measure_zero volume)
  have hne : ∀ᵐ x ∂law p, x ∉ S := by simpa [ae_iff] using hzero
  obtain ⟨x, hx, hx'⟩ := (heq.and hne).exists
  have hz : (wave t x).re = 1 := (sub_eq_zero.mp hx).symm
  rw [wave, ← Complex.ofReal_mul, Complex.exp_mul_I] at hz
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at hz
  have hc' : Real.cos (t*x) = 1 := by
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] using hz
  obtain ⟨n, hn'⟩ := (Real.cos_eq_one_iff _).mp hc'
  exact hx' ⟨n, (div_eq_iff ht).mpr (hn'.trans (mul_comm t x))⟩

end MathPapers.FiniteBandFourierOptimization
