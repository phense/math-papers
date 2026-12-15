module

public import OneSidedSmoothing.GreenPrimitive

/-!
# Pointwise survival comparisons
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {v p f g : ℝ → ℝ} {ν μ : Measure ℝ} {x : ℝ}

theorem right_frequent (h : f =ᵐ[volume] g) (x : ℝ) :
    ∃ᶠ y in 𝓝[>] x, f y = g y := by
  intro hn
  obtain ⟨z,hz,hz'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  have he : volume (Ioo x z) = 0 := measure_mono_null hz' (ae_iff.mp h)
  rw [volume_Ioo] at he
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hz)).ne' he

theorem right_tail (ν : Measure ℝ) [IsFiniteMeasure ν] (hx : 0 ≤ x) :
    Tendsto (surv ν) (𝓝[>] x) (𝓝 (ν.real (Ioi x))) := by
  have hi : IntegrableOn (fun _ ↦ (1:ℝ)) (Ioi x) ν := (integrable_const _).integrableOn
  have ht := continuousWithinAt_Ioi_iff_Ici.mpr hi.continuousWithinAt_Ici_primitive_Ioi
  simp only [setIntegral_const,smul_eq_mul,mul_one] at ht
  refine ht.tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (indicator_of_mem (mem_Ioi.mpr (hx.trans_lt hy))
    (fun z ↦ ν.real (Ioi z))).symm

theorem variation_point [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (h : Variation ν μ v) (x : ℝ) : v x = surv ν x - surv μ x := by
  rcases le_or_gt x 0 with hx|hx
  · rw [h.left x hx,surv_nonpos _ hx,surv_nonpos _ hx,sub_zero]
  · have hh := tendsto_nhds_unique_of_frequently_eq
      (h.continuous.continuousWithinAt (x := x) (s := Ioi x)).tendsto
      ((right_tail ν hx.le).sub (right_tail μ hx.le)) (right_frequent h.rep x)
    simp only [surv,indicator_of_mem (mem_Ioi.mpr hx)]
    exact hh

end Response

end MathPapers.OneSidedSmoothing
