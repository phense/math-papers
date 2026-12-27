-- SPDX-License-Identifier: CC-BY-4.0
module

public import FiniteBandFourierOptimization.Foundation.Angular
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Triangular averaging for the real part of a characteristic function

The cosine transform of the triangle is nonnegative. Pairing with two
opposite translations detects a short interval. Pairing with the convolution
square gives a sign for the quadratic term in the phase estimate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology

namespace MathPapers.FiniteBandFourierOptimization.Fejer

variable {T t x : ℝ} {μ : Measure ℝ}

def weight (T t : ℝ) := 1 - t/T

def triangle (T x : ℝ) := ∫ t in Ioc 0 T, weight T t * cos (t*x)

theorem weight_mem (ht : t ∈ Ioc 0 T) : weight T t ∈ Icc (0:ℝ) 1 := by
  have hp := ht.1.trans_le ht.2
  exact ⟨sub_nonneg.mpr ((div_le_one hp).mpr ht.2),
    sub_le_self _ (div_nonneg ht.1.le hp.le)⟩

theorem weight_mass (hT : 0 < T) : (∫ t in Ioc 0 T, weight T t) = T/2 := by
  have hd (t : ℝ) : HasDerivAt (fun y ↦ y - y^2/(2*T)) (weight T t) t := by
    convert (hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const (2*T)) using 1
    simp [weight]
    ring
  have hc : Continuous (weight T) := by unfold weight; fun_prop
  rw [← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hd t) (hc.intervalIntegrable _ _)]
  field_simp
  ring

theorem triangle_zero (hT : 0 < T) : triangle T 0 = T/2 := by
  simp [triangle, weight_mass hT]

theorem triangle_eq (hT : 0 < T) (hx : x ≠ 0) :
    triangle T x = (1 - cos (T*x))/(T*x^2) := by
  let F (t : ℝ) := (1-t/T)*sin (t*x)/x - cos (t*x)/(T*x^2)
  have hd (t : ℝ) : HasDerivAt F (weight T t * cos (t*x)) t := by
    have hu := (hasDerivAt_id' t).mul_const x
    have hv := (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id' t).div_const T)
    convert ((hv.mul hu.sin).div_const x).sub (hu.cos.div_const (T*x^2)) using 1
    simp only [weight, Pi.sub_apply]
    field_simp
    ring
  have hc : Continuous (fun t ↦ weight T t * cos (t*x)) := by unfold weight; fun_prop
  rw [triangle, ← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hd t) (hc.intervalIntegrable _ _)]
  simp [F, hT.ne']
  ring

theorem triangle_nonneg (hT : 0 < T) (x : ℝ) : 0 ≤ triangle T x := by
  by_cases hx : x = 0
  · rw [hx, triangle_zero hT]; positivity
  rw [triangle_eq hT hx]
  exact div_nonneg (sub_nonneg.mpr (cos_le_one _)) (by positivity)

theorem triangle_floor (hT : 0 < T) (hx : |x| ≤ 1/T) : T/4 ≤ triangle T x := by
  have hc : Continuous (fun t ↦ weight T t * cos (t*x)) := by unfold weight; fun_prop
  have hw : Continuous (weight T) := by unfold weight; fun_prop
  have hi := (hw.integrableOn_Icc (a:=0) (b:=T) (μ:=volume)).mono_set Ioc_subset_Icc_self
  have hj := (hc.integrableOn_Icc (a:=0) (b:=T) (μ:=volume)).mono_set Ioc_subset_Icc_self
  have h : (∫ t in Ioc 0 T, weight T t * (1/2)) ≤ triangle T x := by
    apply setIntegral_mono_on (hi.mul_const _) hj measurableSet_Ioc
    intro t ht
    apply mul_le_mul_of_nonneg_left _ (weight_mem ht).1
    have hb : |t*x| ≤ 1 := by
      rw [abs_mul, abs_of_pos ht.1]
      exact (mul_le_mul ht.2 hx (abs_nonneg x) hT.le).trans_eq (mul_one_div_cancel hT.ne')
    have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs, one_pow] at hs
    linarith only [hs, one_sub_sq_div_two_le_cos (x:=t*x)]
  rw [integral_mul_const, weight_mass hT] at h
  linarith only [h]

variable [IsProbabilityMeasure μ]

theorem mean_cos (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    (∫ y, cos (t*y) ∂μ) = (charFun μ t).re := by
  have hi : Integrable (wave t) μ :=
    (integrable_const (1:ℝ)).mono' (by unfold wave; fun_prop) (ae_of_all _ fun _ ↦ by simp)
  have he (y : ℝ) : cos (t*y) = (wave t y).re := by
    rw [wave, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [charFun_apply_real]
  exact (integral_congr_ae (ae_of_all _ he)).trans (integral_re hi)

def pair (T x y t : ℝ) := 2 * weight T t * cos (t*x) * cos (t*y)

theorem pair_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (T x : ℝ) :
    Integrable (Function.uncurry (pair T x)) (μ.prod (volume.restrict (Ioc 0 T))) := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; finiteness⟩
  have he : ∀ᵐ z ∂μ.prod (volume.restrict (Ioc 0 T)), z.2 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  refine (integrable_const (2:ℝ)).mono' (by unfold Function.uncurry pair weight; fun_prop) ?_
  filter_upwards [he] with z hz
  simp only [Function.uncurry, pair, Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_mem hz).1,
    abs_of_pos (show (0:ℝ)<2 by norm_num)]
  exact (mul_le_of_le_one_right (by have := (weight_mem hz).1; positivity)
    (abs_cos_le_one _)).trans ((mul_le_of_le_one_right (by have := (weight_mem hz).1; positivity)
    (abs_cos_le_one _)).trans (mul_le_of_le_one_right (by norm_num) (weight_mem hz).2))

theorem pair_eq (T x y : ℝ) :
    (∫ t in Ioc 0 T, pair T x y t) = triangle T (y-x) + triangle T (y+x) := by
  have hi (z : ℝ) : IntegrableOn (fun t ↦ weight T t * cos (t*z)) (Ioc 0 T) :=
    (show Continuous (fun t ↦ weight T t * cos (t*z)) by unfold weight; fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  rw [triangle, triangle, ← integral_add (hi _) (hi _)]
  apply integral_congr_ae
  filter_upwards with t
  rw [pair, mul_sub t, mul_add t, cos_sub, cos_add]
  ring

theorem pair_average (μ : Measure ℝ) [IsProbabilityMeasure μ] (T x : ℝ) :
    Integrable (fun y ↦ triangle T (y-x) + triangle T (y+x)) μ ∧
    (∫ y, triangle T (y-x) + triangle T (y+x) ∂μ) =
      ∫ t in Ioc 0 T, 2 * weight T t * cos (t*x) * (charFun μ t).re := by
  have hi := pair_integrable μ T x
  simp_rw [← pair_eq]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  simp_rw [pair, integral_const_mul, mean_cos]

theorem convolution_sign (μ : Measure ℝ) [IsProbabilityMeasure μ] (hT : 0 < T) :
    0 ≤ ∫ t in Ioc 0 T, weight T t * (charFun μ t ^ 2).re := by
  have h : 0 ≤ ∫ y, triangle T (y-0) + triangle T (y+0) ∂(μ ∗ μ) :=
    integral_nonneg fun _ ↦ add_nonneg (triangle_nonneg hT _) (triangle_nonneg hT _)
  rw [(pair_average (μ ∗ μ) T 0).2] at h
  simp only [mul_zero, cos_zero, mul_one, charFun_conv, mul_assoc, ← sq, integral_const_mul] at h
  linarith only [h]

/-- A common estimate for a singleton and for an interval around any center. -/
theorem local_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] (hT : 0 < T)
    (x : ℝ) {S : Set ℝ} (hS : MeasurableSet S) {b : ℝ}
    (hb : ∀ y ∈ S, b ≤ triangle T (y-x)) :
    μ.real S * b ≤ ∫ t in Ioc 0 T, 2 * weight T t * |(charFun μ t).re| := by
  obtain ⟨hi, he⟩ := pair_average μ T x
  have hc := (integrable_const (μ:=μ) b).indicator hS
  have hh := integral_mono hc hi fun y ↦ by
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
      exact (hb y hy).trans (le_add_of_nonneg_right (triangle_nonneg hT _))
    rw [indicator_of_notMem hy]
    exact add_nonneg (triangle_nonneg hT _) (triangle_nonneg hT _)
  rw [integral_indicator_const b hS, smul_eq_mul, he] at hh
  refine hh.trans (setIntegral_mono_on ?_ ?_ measurableSet_Ioc ?_)
  · exact (show Continuous (fun t ↦ 2 * weight T t * cos (t*x) * (charFun μ t).re)
      by unfold weight; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact (show Continuous (fun t ↦ 2 * weight T t * |(charFun μ t).re|)
      by unfold weight; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  intro t ht
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (weight_mem ht).1)
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

end MathPapers.FiniteBandFourierOptimization.Fejer
