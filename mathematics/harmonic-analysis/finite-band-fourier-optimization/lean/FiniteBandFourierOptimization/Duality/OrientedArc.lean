-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.OrientedArc. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Angular

/-!
# Oriented intervals for densities of arbitrary sign on the line
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Plane

variable {x y t : ℝ}

def arc (y x : ℝ) : ℝ := (if x < y then 1 else 0) - (if x < 0 then 1 else 0)

theorem arc_right (hy : 0 ≤ y) :
    arc y = (Ico 0 y).indicator (fun _ ↦ (1:ℝ)) := by
  funext x
  by_cases hx : x < 0
  · simp [arc,Set.indicator,hx,hx.trans_le hy,hx.not_ge]
  simp [arc,Set.indicator,hx,not_lt.mp hx]

theorem arc_left (hy : y ≤ 0) :
    arc y = (Ico y 0).indicator (fun _ ↦ (-1:ℝ)) := by
  funext x
  by_cases hx : x < y
  · simp [arc,Set.indicator,hx,hx.trans_le hy,hx.not_ge]
  by_cases h : x < 0 <;> simp [arc,Set.indicator,hx,not_lt.mp hx,h]

theorem arc_measurable : Measurable (Function.uncurry arc) := by
  exact (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    measurable_const measurable_const).sub (Measurable.ite
      (measurableSet_lt measurable_snd measurable_const) measurable_const measurable_const)

theorem arc_integrable (y : ℝ) : Integrable (arc y) := by
  rcases le_total 0 y with h|h
  · rw [arc_right h]
    exact (integrableOn_const (by rw [Real.volume_Ico];finiteness)).integrable_indicator measurableSet_Ico
  · rw [arc_left h]
    exact (integrableOn_const (by rw [Real.volume_Ico];finiteness)).integrable_indicator measurableSet_Ico

theorem arc_weight (y : ℝ) : (∫ x, |arc y x|) = |y| := by
  rcases le_total 0 y with h|h
  · rw [arc_right h,abs_of_nonneg h]
    simp only [← Real.norm_eq_abs,norm_indicator_eq_indicator_norm,
      integral_indicator measurableSet_Ico,setIntegral_const,volume_real_Ico,sub_zero,max_eq_left h,
      norm_one,smul_eq_mul,mul_one]
  · rw [arc_left h,abs_of_nonpos h]
    simp only [← Real.norm_eq_abs,norm_indicator_eq_indicator_norm,
      integral_indicator measurableSet_Ico,setIntegral_const,volume_real_Ico,zero_sub,
      max_eq_left (neg_nonneg.mpr h),norm_neg,norm_one,smul_eq_mul,mul_one]

theorem arc_hat (y t : ℝ) : hat (arc y) t = ∫ x in (0:ℝ)..y, wave t x := by
  rcases le_total 0 y with h|h
  · have hh (x : ℝ) : wave t x * (arc y x : ℂ) = (Ico 0 y).indicator (wave t) x := by
      by_cases hx : x ∈ Ico 0 y <;> simp [arc_right h,hx]
    simp only [hat,hh,integral_indicator measurableSet_Ico,integral_Ico_eq_integral_Ioc,
      intervalIntegral.integral_of_le h]
  · have hh (x : ℝ) : wave t x * (arc y x : ℂ) = -(Ico y 0).indicator (wave t) x := by
      by_cases hx : x ∈ Ico y 0 <;> simp [arc_left h,hx]
    simp only [hat,hh,integral_neg,integral_indicator measurableSet_Ico,integral_Ico_eq_integral_Ioc,
      intervalIntegral.integral_of_ge h]

theorem arc_moment (y : ℝ) : hat (arc y) 0 = (y:ℂ) := by
  rw [arc_hat]
  simp [wave]

theorem arc_wave (y t : ℝ) :
    (t:ℂ)*Complex.I*hat (arc y) t = wave t y-1 := by
  by_cases ht : t = 0
  · simp [ht,wave]
  have hi : (t:ℂ)*Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast ht) Complex.I_ne_zero
  have hw : wave t = fun x : ℝ ↦ Complex.exp (((t : ℂ)*Complex.I)*x) := by
    funext x;unfold wave;ring_nf
  rw [arc_hat,hw,integral_exp_mul_complex hi,mul_div_cancel₀ _ hi]
  simp

end Plane

end MathPapers.FiniteBandFourierOptimization
