module

public import OneSidedSmoothing.ResponsePositive

/-!
# Interval Green functions as differences of uniform survival functions
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {x y t : ℝ} {a : ℝ} {μ : Measure ℝ}

def green (x : ℝ) :=
  amplify x (surv (law flat) - surv (dilate x (law flat)))

theorem flat_survival (hy : 0 < y) : surv (law flat) y = max (1-y) 0 := by
  rw [flat_window.survival_formula y hy,flat,setIntegral_indicator measurableSet_Ioo]
  have he : Ioi y ∩ Ioo (0:ℝ) 1 = Ioo y 1 := by
    ext z
    exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,hy.trans h.1,h.2⟩⟩
  rw [he,setIntegral_const,smul_eq_mul,mul_one,volume_real_Ioo]

theorem green_value (hx : 0 < x) (hy : 0 < y) :
    green x y = x*max (1-y) 0 - max (x-y) 0 := by
  rw [green,amplify,Pi.sub_apply,surv_dilate hx,flat_survival hy,
    flat_survival (mul_pos (inv_pos.mpr hx) hy),mul_sub,sub_right_inj,mul_max_of_nonneg _ _ hx.le,
    mul_zero,mul_sub,mul_one,mul_inv_cancel_left₀ hx.ne']

theorem green_left (hx : x ∈ Ioc (0:ℝ) 1) (hy : y ∈ Ioc (0:ℝ) x) :
    green x y = (1-x)*y := by
  rw [green_value hx.1 hy.1,max_eq_left (sub_nonneg.mpr (hy.2.trans hx.2)),
    max_eq_left (sub_nonneg.mpr hy.2)]
  ring

theorem green_right (hx : 0 < x) (hy : y ∈ Ioc x 1) :
    green x y = x*(1-y) := by
  rw [green_value hx (hx.trans hy.1),max_eq_left (sub_nonneg.mpr hy.2),
    max_eq_right (sub_nonpos.mpr hy.1.le),sub_zero]

theorem green_off (hx : x ∈ Ioc (0:ℝ) 1) (y : ℝ) (hy : y ∉ Ioo (0:ℝ) 1) :
    green x y = 0 := by
  rcases le_or_gt y 0 with h|h
  · rw [green,amplify,Pi.sub_apply,surv_nonpos _ h,surv_nonpos _ h,sub_zero,mul_zero]
  · have hh := le_of_not_gt (fun hl ↦ hy ⟨h,hl⟩)
    rw [green_value hx.1 h,max_eq_right (sub_nonpos.mpr hh),
      max_eq_right (sub_nonpos.mpr (hx.2.trans hh)),mul_zero,sub_zero]

theorem tail_both (h : LawAt μ a) : Both (surv μ) := by
  have := h.1
  refine ⟨h.surv_integrable,(memLp_two_iff_integrable_sq
    h.surv_integrable.aestronglyMeasurable).mpr ?_⟩
  have hm := measurable_surv μ
  refine h.surv_integrable.mono' (by apply Measurable.aestronglyMeasurable;fun_prop)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),sq]
  apply mul_le_of_le_one_left (surv_nonneg _ _)
  by_cases hz : 0 < z
  · rw [surv,indicator_of_mem (mem_Ioi.mpr hz)]
    exact measureReal_le_one
  simp [surv,hz]

theorem green_both (hx : 0 < x) : Both (green x) := by
  have hf := flat_window.at_first
  have hh := (tail_both hf).sub (tail_both (hf.dilate hx))
  exact ⟨hh.l1.const_mul _,hh.l2.const_mul _⟩

theorem green_transform (hx : 0 < x) (t : ℝ) :
    (t:ℂ)*Complex.I * hat (green x) t = x * (hat flat t-hat flat (x*t)) := by
  have hf := flat_window.at_first
  rw [green,amplify_hat,hat_sub hf.surv_integrable (hf.dilate hx).surv_integrable,
    mul_left_comm,mul_sub,hf.char_surv,(hf.dilate hx).char_surv,dilate,
    charFun_map_mul,flat_window.char,sub_sub_sub_cancel_right]

end Response

end MathPapers.OneSidedSmoothing
