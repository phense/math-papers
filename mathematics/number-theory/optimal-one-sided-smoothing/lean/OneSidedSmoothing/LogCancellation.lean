module

public import OneSidedSmoothing.LogDifference
public import OneSidedSmoothing.LogKernel

/-!
# An exact logarithmic Fourier cancellation for a half-line variation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace HalfLog

variable {u : ℝ → ℝ} {μ ν : Measure ℝ} {R : ℝ}

theorem real_zero (hu : Both u) (hs : ∀ x ≤ 0, u x = 0) (hf : Integrable (hat u)) :
    (∫ t in Ioi 0, (hat u t).re) = 0 := by
  have hc := continuous_hat hu.l1
  have ht : Tendsto (fun a ↦ ∫ t in Ioi 0, a*kernel u a t) atTop
      (𝓝 (∫ t in Ioi 0, (hat u t).re)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hf.norm.integrableOn ?_
    · exact Eventually.of_forall fun a ↦ by
        apply Measurable.aestronglyMeasurable
        unfold kernel
        fun_prop
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
      exact ae_of_all _ fun t ↦ by
        rw [norm_mul,Real.norm_of_nonneg ha.le]
        exact (mul_le_mul_of_nonneg_left (kernel_bound u ha t) ha.le).trans_eq
          (mul_div_cancel₀ _ ha.ne')
    · refine ae_of_all _ fun t ↦ ?_
      have hl := tendsto_inv_atTop_zero (𝕜 := ℝ)
      have hd := (tendsto_const_nhds (x := (hat u t).re)).sub
        ((hl.const_mul t).mul_const (hat u t).im)
      have he := (tendsto_const_nhds (x := (1:ℝ))).add ((hl.const_mul t).pow 2)
      have hx := hd.div he (by simp)
      simp only [mul_zero,zero_mul,sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero,div_one] at hx
      refine hx.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
      simp only [Pi.div_apply,kernel]
      field_simp
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
  rw [integral_const_mul,kernel_zero hu hs ha,mul_zero]

theorem finite_integral (hu : Both u) (hs : ∀ x ≤ 0, u x = 0) (hf : Integrable (hat u)) (hR : 1 ≤ R) :
    (∫ t in Ioi 0, cut u R t) = 0 := by
  have hr := zero_lt_one.trans_le hR
  have hi := inv_pos.mpr hr
  have hl := (inv_le_one_of_one_le₀ hR).trans hR
  let G (t a : ℝ) := kernel u a t
  have hh : IntegrableOn (fun _ ↦ (1:ℝ)) (Ioc R⁻¹ R) :=
    integrableOn_const (by rw [Real.volume_Ioc]; finiteness)
  have hc := continuous_hat hu.l1
  have hG : Integrable (Function.uncurry G)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc R⁻¹ R))) := by
    refine ((hf.norm.integrableOn.div_const R⁻¹).mul_prod hh).mono'
      (by apply Measurable.aestronglyMeasurable; unfold G Function.uncurry kernel; fun_prop) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
      with x hx
    dsimp only [Function.uncurry,G]
    rw [mul_one]
    exact (kernel_bound u (hi.trans hx.1) _).trans
      (div_le_div_of_nonneg_left (norm_nonneg _) hi hx.1.le)
  have hp (t : ℝ) : (∫ a in Ioc R⁻¹ R, G t a) =
      primitive u t R - primitive u t R⁻¹ := by
    have hd (a : ℝ) (ha : a ∈ uIcc R⁻¹ R) :
        HasDerivAt (primitive u t) (G t a) a := by
      rw [uIcc_of_le hl] at ha
      exact kernel_primitive u t (hi.trans_le ha.1)
    have hg : IntegrableOn (G t) (Ioc R⁻¹ R) := by
      refine (hh.const_mul (‖hat u t‖/R⁻¹)).mono'
        (by apply Measurable.aestronglyMeasurable; unfold G kernel; fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      rw [mul_one]
      exact (kernel_bound u (hi.trans ha.1) _).trans
        (div_le_div_of_nonneg_left (norm_nonneg _) hi ha.1.le)
    rw [← intervalIntegral.integral_of_le hl,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr hg)]
  have he (t : ℝ) : cut u R t = log R*(hat u t).re - ∫ a in Ioc R⁻¹ R, G t a := by
    rw [cut_eq u hr,hp]; ring
  have h₀ := real_zero hu hs hf
  have hz : (∫ a in Ioc R⁻¹ R, ∫ t in Ioi 0, G t a) = 0 := by
    refine Eq.trans ?_ (integral_zero (μ := volume.restrict (Ioc R⁻¹ R)) (G := ℝ))
    exact setIntegral_congr_fun measurableSet_Ioc fun a ha ↦
      kernel_zero hu hs (hi.trans ha.1)
  have hh' : IntegrableOn (fun t ↦ log R*(hat u t).re) (Ioi 0) :=
    hf.re.integrableOn.const_mul _
  have hi' : IntegrableOn (fun t ↦ ∫ a in Ioc R⁻¹ R, G t a) (Ioi 0) := hG.integral_prod_left
  simp_rw [he]
  rw [integral_sub hh' hi',integral_const_mul,h₀,
    integral_integral_swap hG,hz,mul_zero,sub_zero]

def weighted (u : ℝ → ℝ) :=
  IntegrableOn (fun t ↦ |log t| * ‖hat u t‖) (Ioi 0)

/-- Real part of the one-sided logarithm, with its exact imaginary companion.
There are no boundary values or principal values in this formula. -/
theorem cancellation_general (hu : Both u) (hs : ∀ x ≤ 0, u x = 0) (hf : Integrable (hat u)) (hw : weighted u) :
    (∫ t in Ioi 0, log t * (hat u t).re) = -(π/2) * ∫ t in Ioi 0, (hat u t).im := by
  unfold weighted at hw
  have hc := continuous_hat hu.l1
  have hi : IntegrableOn (fun t ↦ (|log t|+π)*‖hat u t‖) (Ioi 0) := by
    simp only [add_mul]
    exact hw.add
      (hf.norm.integrableOn.const_mul _)
  let f (t : ℝ) := log t * (hat u t).re + (π/2)*(hat u t).im
  have ht : Tendsto (fun R ↦ ∫ t in Ioi 0, cut u R t) atTop (𝓝 (∫ t in Ioi 0, f t)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
    · exact Eventually.of_forall fun R ↦ by
        apply Measurable.aestronglyMeasurable
        unfold cut realLog angle
        fun_prop
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact cut_bound hR ht u
    · exact (ae_restrict_mem measurableSet_Ioi).mono (fun t ht ↦ cut_limit ht u)
  have hl : (∫ t in Ioi 0, f t) = 0 :=
    tendsto_nhds_unique ht (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono
      fun _ hR ↦ (finite_integral hu hs hf hR).symm))
  have h₁ : IntegrableOn (fun t ↦ log t * (hat u t).re) (Ioi 0) := by
    refine hw.mono'
      (by apply Measurable.aestronglyMeasurable; fun_prop) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
  have h₂ : IntegrableOn (fun t ↦ (π/2)*(hat u t).im) (Ioi 0) :=
    hf.im.integrableOn.const_mul _
  unfold f at hl
  rw [integral_add h₁ h₂,integral_const_mul] at hl
  linarith

theorem cancellation (hu : Variation ν μ u) (hw : weighted u) :
    (∫ t in Ioi 0, log t * (hat u t).re) = -(π/2) * ∫ t in Ioi 0, (hat u t).im :=
  cancellation_general hu.both hu.left hu.fourier hw

end HalfLog

end MathPapers.OneSidedSmoothing
