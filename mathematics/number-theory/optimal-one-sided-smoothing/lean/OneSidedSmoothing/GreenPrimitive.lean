module

public import OneSidedSmoothing.ResponseFormula

/-!
# An integral formula for the regular part of the limiting response
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

open Regularity (interval_of_square)

variable {v p f : ℝ → ℝ} {a x : ℝ}

def ramp (a : ℝ) := (Ioc (0:ℝ) a).indicator (fun z ↦ a-z)

theorem ramp_product (hf : MemLp f 2) (a : ℝ) :
    Integrable (fun y ↦ f y * ramp a y) := by
  have hh : IntervalIntegrable (fun y ↦ f y * (a-y)) volume 0 a :=
    (interval_of_square hf _ _).mul_continuousOn (by fun_prop)
  rw [ramp]
  simp_rw [← Set.indicator_mul_right]
  exact hh.1.integrable_indicator measurableSet_Ioc

theorem ramp_integral (hf : MemLp f 2) (ha : 0 ≤ a) :
    (∫ y, f y * ramp a y) = ∫ t in (0:ℝ)..a, ∫ y in (0:ℝ)..t, f y := by
  let μ := volume.restrict (Ioc (0:ℝ) a)
  let G (t y : ℝ) := if y < t then f y else 0
  have hi : Integrable f μ := (interval_of_square hf _ _).1
  have hj : Integrable (Function.uncurry G) (μ.prod μ) := by
    have hh := hi.comp_snd μ
    exact hh.indicator (measurableSet_lt measurable_snd measurable_fst)
  have he (t : ℝ) (ht : t ∈ Ioc (0:ℝ) a) :
      (∫ y, G t y ∂μ) = ∫ y in (0:ℝ)..t, f y := by
    change (∫ y in Ioc (0:ℝ) a, (Iio t).indicator f y) = _
    have h : Ioc (0:ℝ) a ∩ Iio t = Ioo 0 t := by
      ext z
      exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,h.2.le.trans ht.2⟩,h.2⟩⟩
    rw [setIntegral_indicator measurableSet_Iio,h,intervalIntegral.integral_of_le ht.1.le,
      integral_Ioc_eq_integral_Ioo]
  have hk (y : ℝ) (hy : y ∈ Ioc (0:ℝ) a) : (∫ t, G t y ∂μ) = f y * (a-y) := by
    change (∫ t in Ioc (0:ℝ) a, (Ioi y).indicator (fun _ ↦ f y) t) = _
    have h : Ioc (0:ℝ) a ∩ Ioi y = Ioc y a := by
      ext z
      exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨hy.1.trans h.1,h.2⟩,h.1⟩⟩
    rw [setIntegral_indicator measurableSet_Ioi,h,setIntegral_const,volume_real_Ioc,
      max_eq_left (sub_nonneg.mpr hy.2),smul_eq_mul,mul_comm]
  unfold ramp
  simp_rw [← Set.indicator_mul_right]
  rw [integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le ha]
  exact (integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono
    fun y hy ↦ (hk y hy).symm)).trans ((integral_integral_swap hj).symm.trans
      (integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono he)))

def primitive2 (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, ∫ y in (0:ℝ)..t, f y

theorem green_primitive (hf : MemLp f 2) (hx : x ∈ Icc (0:ℝ) 1) :
    greenIntegral f x = x*primitive2 f 1 - primitive2 f x := by
  rcases hx.1.eq_or_lt with rfl|h
  · simp [greenIntegral,green,amplify,primitive2]
  have he (y : ℝ) : f y*green x y = x*(f y*ramp 1 y)-f y*ramp x y := by
    rw [green_split ⟨h,hx.2⟩,mul_sub,mul_left_comm]
    rfl
  simp only [greenIntegral,he,integral_sub ((ramp_product hf 1).const_mul _) (ramp_product hf x),
    integral_const_mul,ramp_integral hf zero_le_one,ramp_integral hf h.le,primitive2]

end Response

end MathPapers.OneSidedSmoothing
