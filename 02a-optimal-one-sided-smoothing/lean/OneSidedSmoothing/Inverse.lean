module

public import OneSidedSmoothing.Bias

/-!
# An inverse for the square-root tilt and its exact costs
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {p : ℝ → ℝ} {μ : Measure ℝ} {d s y : ℝ}

theorem Side.inverse_avg [IsProbabilityMeasure μ] (hs : Side s) (hd : 0 < d)
    (hb : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 8) :
    average (unbias μ s d) Real.sqrt = (average μ (bias s d))⁻¹ := by
  have hw := hs.weight hd hb
  have hm : Measurable (ratioMap s d) := by unfold ratioMap; fun_prop
  rw [unbias,average,hw.integral hm Real.continuous_sqrt.measurable]
  simp [smul_eq_mul,bias_cancel]

theorem Side.inverse_law [IsProbabilityMeasure μ] (hs : Side s) (hd : 0 < d)
    (hb : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 8) : logLaw (unbias μ s d) d = μ := by
  have hw := hs.weight hd hb
  have h := hs.unbias_dilation hd hb
  have := (h.pole_bound hd).1.1
  have hm : Measurable (ratioMap s d) := by unfold ratioMap; fun_prop
  apply Measure.ext_of_charFun
  funext t
  change charFun (logLaw (unbias μ s d) d) t = _
  rw [logLaw,charFun_apply_real,charFun_apply_real]
  change (∫ x, wave t x ∂tilt (unbias μ s d) Real.sqrt (coord d)) = ∫ y, wave t y ∂μ
  rw [h.root.integral (coord_measurable d) (show Measurable (wave t) by unfold wave; fun_prop),
    hs.inverse_avg hd hb,inv_inv]
  have hg : Measurable (fun x ↦ √x • wave t (coord d x)) := by
    have := coord_measurable d
    unfold wave
    fun_prop
  rw [unbias,hw.integral hm hg,smul_inv_smul₀ hw.avg.ne']
  refine integral_congr_ae (hb.mono fun y hy ↦ ?_)
  simp only [← mul_smul,bias_cancel,one_smul,hs.coord_ratio hd hy.1]

theorem Side.inverse_bound [IsProbabilityMeasure μ] (hs : Side s) (hd : 0 < d)
    (hb : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 8) :
    (average μ (bias s d))⁻¹ ≤ exp (4*d) := by
  have hw := hs.weight hd hb
  have h := integral_mono_ae (integrable_const (exp (-(4*d)))) hw.int
    (hb.mono fun _ hy ↦ (hs.bias_bounds hd hy).1)
  have he : exp (-(4*d)) ≤ average μ (bias s d) := by simpa [average] using h
  rw [exp_neg] at he
  exact (inv_le_comm₀ hw.avg (exp_pos _)).mpr he

theorem Side.displacement_bound (hs : Side s) (hd : 0 < d) (hy : y ∈ Icc (0 : ℝ) 8) :
    bias s d y * |ratioMap s d y - 1| ≤ d * exp (4*d) * y := by
  have h₁ := (hs.bias_bounds hd hy).2
  have h₂ : s*d*y/2 ≤ 4*d := by linarith [(abs_le.mp (hs.size hd hy)).2]
  have hh := exp_gap_le h₂ (exp_le_exp.mp h₁)
  rw [show s*d*y/2 - -(s*d*y/2) = s*d*y by ring,abs_mul,abs_mul,hs.abs,
    abs_of_pos hd,abs_of_nonneg hy.1,one_mul] at hh
  have he : bias s d y * |ratioMap s d y - 1| =
      |bias s d y * (ratioMap s d y - 1)| := by
    rw [abs_mul,abs_of_pos (show 0 < bias s d y from exp_pos _)]
  rw [he,mul_sub,bias_ratio,mul_one,bias]
  exact hh.trans_eq (by ring)

theorem Side.inverse_pole {a : ℝ} (hs : Side s) (hd : 0 < d) (hμ : LawAt μ a)
    (hb : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 8) :
    displacement (unbias μ s d) ≤ exp (8*d)*d*a := by
  have := hμ.1
  have hw := hs.weight hd hb
  have hm : Measurable (ratioMap s d) := by unfold ratioMap; fun_prop
  have hl := hb.mono (fun _ hy ↦ hs.displacement_bound hd hy)
  have hi : Integrable (fun y ↦ bias s d y * |ratioMap s d y - 1|) μ := by
    refine (hμ.2.2.1.const_mul (d*exp (4*d))).mono'
      (by unfold bias ratioMap; fun_prop) ?_
    filter_upwards [hl] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (hw.nn _) (abs_nonneg _))]
    exact hu
  have ht := integral_mono_ae hi (hμ.2.2.1.const_mul (d*exp (4*d))) hl
  simp only [id_eq] at ht
  rw [integral_const_mul,hμ.2.2.2] at ht
  rw [displacement,unbias,hw.integral hm
    (show Measurable (fun y : ℝ ↦ |y-1|) by fun_prop)]
  simp only [smul_eq_mul]
  refine (mul_le_mul (hs.inverse_bound hd hb) ht
    (integral_nonneg (fun _ ↦ mul_nonneg (hw.nn _) (abs_nonneg _))) (exp_pos _).le).trans_eq ?_
  rw [show 8*d = 4*d + 4*d by ring,exp_add]
  ring

end Prime

end MathPapers.OneSidedSmoothing
