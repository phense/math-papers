-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.Survival. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Reflection
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Survival functions of half-line laws
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

/-- Both the zero extension and the choice of the open tail are intentional. -/
def surv (μ : Measure ℝ) (x : ℝ) : ℝ :=
  (Ioi (0 : ℝ)).indicator (fun z ↦ μ.real (Ioi z)) x

theorem surv_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ surv μ x := by
  by_cases h : x ∈ Ioi (0 : ℝ)
  · rw [surv, indicator_of_mem h]; exact measureReal_nonneg
  · rw [surv, indicator_of_notMem h]

theorem surv_nonpos (μ : Measure ℝ) {x : ℝ} (h : x ≤ 0) : surv μ x = 0 :=
  indicator_of_notMem (notMem_Ioi.mpr h) _

theorem surv_mono {μ : Measure ℝ} [IsFiniteMeasure μ] : Antitone (fun x : ℝ ↦ μ.real (Ioi x)) :=
  fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)

theorem measurable_surv (μ : Measure ℝ) [IsFiniteMeasure μ] : Measurable (surv μ) :=
  surv_mono.measurable.indicator measurableSet_Ioi

theorem continuousAt_surv_neg (μ : Measure ℝ) {x : ℝ} (hx : x < 0) :
    ContinuousAt (surv μ) x := by
  refine (continuousAt_const (y := (0 : ℝ))).congr ?_
  filter_upwards [gt_mem_nhds hx] with y hy using (surv_nonpos μ hy.le).symm

theorem ae_continuousAt_surv (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ x, ContinuousAt (surv μ) x := by
  have ha : ∀ᵐ x, ContinuousAt (fun z ↦ μ.real (Ioi z)) x :=
    ae_iff.mpr (surv_mono.countable_not_continuousAt.measure_zero volume)
  filter_upwards [ha, ae_ne_zero] with x hx hx'
  rcases hx'.lt_or_gt with h | h
  · exact continuousAt_surv_neg μ h
  · refine hx.congr ?_
    filter_upwards [lt_mem_nhds h] with y hy
    exact (indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy) (fun z ↦ μ.real (Ioi z))).symm

private def stepWave (t y x : ℝ) : ℂ := (Ioo 0 y).indicator (wave t) x

private theorem step_integrable {μ : Measure ℝ} {m : ℝ} (h : LawAt μ m) (t : ℝ) :
    Integrable (Function.uncurry (stepWave t)) (μ.prod volume) := by
  have := h.1
  have hm : Measurable (Function.uncurry (stepWave t)) := by
    have hs : MeasurableSet {z : ℝ × ℝ | 0 < z.2 ∧ z.2 < z.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)
    exact (show Measurable (fun z : ℝ × ℝ ↦ wave t z.2) by unfold wave; fun_prop).indicator hs
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · refine ae_of_all _ fun y ↦ IntegrableOn.integrable_indicator ?_ measurableSet_Ioo
    exact (show Continuous (wave t) by unfold wave; fun_prop).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  · refine h.2.2.1.congr ?_
    filter_upwards [h.2.1] with y hy
    simp only [Function.uncurry_apply_pair, stepWave, norm_indicator_eq_indicator_norm,
      wave_norm, integral_indicator measurableSet_Ioo, setIntegral_const, volume_real_Ioo,
      sub_zero, max_eq_left hy, smul_eq_mul, mul_one, id_eq]

private theorem integral_step_x (μ : Measure ℝ) (t x : ℝ) :
    (∫ y, stepWave t y x ∂μ) = wave t x * surv μ x := by
  by_cases hx : 0 < x
  · have hh : (fun y ↦ stepWave t y x) = (Ioi x).indicator (fun _ ↦ wave t x) := by
      funext y
      simp [stepWave, Set.indicator, hx]
    rw [hh, integral_indicator_const _ measurableSet_Ioi, Complex.real_smul, mul_comm, surv,
      indicator_of_mem hx]
  · simp [stepWave, Set.indicator, hx, surv]

theorem LawAt.surv_integrable {μ : Measure ℝ} {m : ℝ} (h : LawAt μ m) :
    Integrable (surv μ) := by
  have := h.1
  refine (step_integrable h 0).integral_prod_right.re.congr (ae_of_all _ fun x ↦ ?_)
  change (∫ y, stepWave 0 y x ∂μ).re = _
  rw [integral_step_x]
  simp [wave]

theorem LawAt.surv_integral {μ : Measure ℝ} {m : ℝ} (h : LawAt μ m) :
    (∫ x, surv μ x) = m := by
  rw [← h.2.2.2, show (∫ x, x ∂μ) = (∫ x in Ioi (0 : ℝ), μ.real (Ioi x)) from
    h.2.2.1.integral_eq_integral_meas_lt h.2.1]
  exact integral_indicator measurableSet_Ioi

private theorem integral_step_y {y : ℝ} (hy : 0 ≤ y) (t : ℝ) :
    ((t : ℂ)*Complex.I) * (∫ x, stepWave t y x) = wave t y - 1 := by
  by_cases ht : t = 0
  · simp [ht, wave]
  have hi : (t : ℂ)*Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast ht) Complex.I_ne_zero
  have hw : wave t = fun x : ℝ ↦ Complex.exp (((t : ℂ)*Complex.I)*x) := by
    funext x; unfold wave; ring_nf
  unfold stepWave
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hy, hw, integral_exp_mul_complex hi, mul_div_cancel₀ _ hi]
  simp

/-- Fubini with the zero-extended survival function, including zero frequency. -/
theorem LawAt.char_surv {μ : Measure ℝ} {m : ℝ} (h : LawAt μ m) (t : ℝ) :
    ((t : ℂ)*Complex.I) * hat (surv μ) t = charFun μ t - 1 := by
  have := h.1
  have hi : Integrable (wave t) μ :=
    (integrable_const (1 : ℝ)).mono' (by unfold wave; fun_prop) (ae_of_all _ fun _ ↦ by simp)
  have he : hat (surv μ) t = ∫ y, ∫ x, stepWave t y x ∂volume ∂μ := by
    rw [integral_integral_swap (step_integrable h t)]
    simp only [integral_step_x, hat]
  rw [he, ← integral_const_mul, show charFun μ t = ∫ y, wave t y ∂μ from charFun_apply_real t,
    show (1 : ℂ) = ∫ _ : ℝ, (1 : ℂ) ∂μ by simp, ← integral_sub hi (integrable_const _)]
  exact integral_congr_ae (h.2.1.mono fun _ hy ↦ integral_step_y hy t)

end MathPapers.FiniteBandFourierOptimization
