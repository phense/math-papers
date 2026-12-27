-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.BilateralPrimitive. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Duality.OrientedArc

/-!
# A two-sided Fourier primitive by Fubini with oriented intervals
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Plane

variable {f : ℝ → ℝ}

def tail (f : ℝ → ℝ) (x : ℝ) := ∫ y in Ioi x, f y

def path (f : ℝ → ℝ) (t y x : ℝ) : ℂ := wave t x * (arc y x : ℂ) * f y

theorem path_integrable (hf : Integrable f) (hm : Integrable (fun y ↦ y*f y)) (t : ℝ) :
    Integrable (Function.uncurry (path f t)) (volume.prod volume) := by
  have ha : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ (arc z.1 z.2 : ℂ)) (volume.prod volume) :=
    (Complex.continuous_ofReal.measurable.comp arc_measurable).aestronglyMeasurable
  have he : AEStronglyMeasurable (Function.uncurry (path f t)) (volume.prod volume) := by
    refine AEStronglyMeasurable.mul (AEStronglyMeasurable.mul ?_ ha)
      hf.ofReal.aestronglyMeasurable.comp_fst
    unfold wave
    fun_prop
  rw [integrable_prod_iff he]
  refine ⟨ae_of_all _ (fun y ↦ (integrable_wave_mul (arc_integrable y).ofReal t).mul_const (f y : ℂ)),
    hm.norm.congr (ae_of_all _ fun y ↦ ?_)⟩
  simp only [Function.uncurry_apply_pair,path,norm_mul,wave_norm,Complex.norm_real,Real.norm_eq_abs,
    one_mul,integral_mul_const,arc_weight]

theorem path_tail (hf : Integrable f) (hz : (∫ x, f x) = 0) (t x : ℝ) :
    (∫ y, path f t y x) = wave t x * tail f x := by
  have hh (y : ℝ) : arc y x * f y =
      (Ioi x).indicator f y - (if x < 0 then 1 else 0)*f y := by
    by_cases h : x < y <;> by_cases k : x < 0 <;> simp [h,k,arc,Set.indicator]
  simp only [path,mul_assoc,← Complex.ofReal_mul,integral_const_mul,integral_complex_ofReal,hh]
  rw [integral_sub (hf.indicator measurableSet_Ioi) (hf.const_mul _),integral_const_mul,hz,
    mul_zero,sub_zero,integral_indicator measurableSet_Ioi,tail]

structure Balanced (f : ℝ → ℝ) : Prop where
  l1 : Integrable f
  moment : Integrable (fun y ↦ y*f y)
  zero : (∫ x, f x) = 0

theorem Balanced.integrable (h : Balanced f) : Integrable (tail f) := by
  refine (path_integrable h.l1 h.moment 0).integral_prod_right.re.congr
    (ae_of_all _ fun x ↦ ?_)
  change (∫ y, path f 0 y x).re = _
  rw [path_tail h.l1 h.zero]
  simp [wave]

theorem Balanced.transform (h : Balanced f) (t : ℝ) :
    hat (tail f) t = ∫ y, hat (arc y) t * f y := by
  have hh (y : ℝ) : hat (arc y) t * f y = ∫ x, path f t y x := by
    rw [hat,← integral_mul_const];rfl
  simp only [hh]
  rw [integral_integral_swap (path_integrable h.l1 h.moment t)]
  simp only [path_tail h.l1 h.zero,hat]

theorem Balanced.area (h : Balanced f) : (∫ x, tail f x) = ∫ y, y*f y := by
  have he := h.transform 0
  rw [hat_zero] at he
  simp only [arc_moment,← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_inj] at he
  exact he

theorem Balanced.frequency (h : Balanced f) (t : ℝ) :
    (t:ℂ)*Complex.I*hat (tail f) t = hat f t := by
  rw [h.transform,← integral_const_mul]
  have hh (y : ℝ) : (t:ℂ)*Complex.I * (hat (arc y) t * f y) =
      wave t y * f y - f y := by
    rw [← mul_assoc,arc_wave,sub_mul,one_mul]
  simp only [hh]
  have hi : Integrable (fun y ↦ (f y : ℂ)) := h.l1.ofReal
  rw [integral_sub (integrable_wave_mul hi t) hi,
    integral_complex_ofReal,h.zero,Complex.ofReal_zero,sub_zero,hat]

theorem tail_continuous (hf : Integrable f) : Continuous (tail f) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (hf.integrableOn (s := Ioi (x-1))).continuousOn_Ici_primitive_Ioi.continuousAt
    (Ici_mem_nhds (by linarith))

end Plane

end MathPapers.FiniteBandFourierOptimization
