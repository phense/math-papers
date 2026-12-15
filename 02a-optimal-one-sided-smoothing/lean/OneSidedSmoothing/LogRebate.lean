module

public import OneSidedSmoothing.LogCancellation
public import OneSidedSmoothing.LogTail

/-!
# An integrable correction for the logarithmic variation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {ν μ : Measure ℝ} {a b : ℝ} {u : ℝ → ℝ}

theorem log_fourier (hu : Variation ν μ u) (hn : IntegrableOn (logKernel ν) (Ioi 0))
    (hm : IntegrableOn (logKernel μ) (Ioi 0)) : HalfLog.weighted u := by
  have hc := continuous_hat hu.l1
  unfold HalfLog.weighted
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1),integrableOn_union]
  constructor
  · refine ((log_at_zero zero_lt_one).abs.mul_const (∫ x, |u x|)).mono'
      (by apply Measurable.aestronglyMeasurable; fun_prop) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ |log t| * ‖hat u t‖)]
    exact mul_le_mul_of_nonneg_left (hat_bound _ _) (abs_nonneg _)
  · refine ((hn.add hm).mono_set (Ioi_subset_Ioi zero_le_one)).mono'
      (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hh := mem_Ioi.mp ht
    have ht' := zero_lt_one.trans hh
    have he := congrArg norm (hu.char t)
    rw [norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht',
      mul_one] at he
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ |log t| * ‖hat u t‖),
      abs_of_nonneg (log_nonneg hh.le),Pi.add_apply,logKernel,logKernel,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (log_nonneg hh.le)
    simp only [kernel,ite_eq_right hh.not_ge,sub_zero,← add_div]
    rw [le_div_iff₀' ht',he]
    exact norm_sub_le _ _

def logRebate (ν μ : Measure ℝ) (u : ℝ → ℝ) (t : ℝ) :=
  log t*(hat u t).re + π/2*(hat u t).im - (logKernel ν t - logKernel μ t)

theorem rebate_integral (hu : Variation ν μ u) (hn : IntegrableOn (logKernel ν) (Ioi 0))
    (hm : IntegrableOn (logKernel μ) (Ioi 0)) :
    IntegrableOn (logRebate ν μ u) (Ioi 0) ∧
      (∫ t in Ioi 0, logRebate ν μ u t) = K μ - K ν := by
  have hh := log_fourier hu hn hm
  have he := HalfLog.cancellation hu hh
  have hc := continuous_hat hu.l1
  unfold HalfLog.weighted at hh
  have hi : IntegrableOn (fun t ↦ log t*(hat u t).re) (Ioi 0) := by
    refine hh.mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
  have hi' : IntegrableOn (fun t ↦ π/2*(hat u t).im) (Ioi 0) :=
    hu.fourier.im.integrableOn.const_mul _
  have hx : IntegrableOn (fun t ↦ log t*(hat u t).re+π/2*(hat u t).im) (Ioi 0) := hi.add hi'
  have hy : IntegrableOn (fun t ↦ logKernel ν t - logKernel μ t) (Ioi 0) := hn.sub hm
  refine ⟨hx.sub hy,?_⟩
  rw [show (logRebate ν μ u) = (fun t ↦ log t*(hat u t).re + π/2*(hat u t).im -
      (logKernel ν t-logKernel μ t)) from rfl,integral_sub hx hy,integral_add hi hi',
      integral_sub hn hm,integral_const_mul,he]
  unfold K
  ring

theorem variation_hat_le (hu : Variation ν μ u) (t : ℝ) :
    ‖hat u t‖ ≤ tailDistance ν μ := by
  refine (hat_bound u t).trans_eq ?_
  exact integral_congr_ae (hu.rep.mono fun x h ↦ by simpa only [Pi.sub_apply] using congrArg (fun y ↦ |y|) h)

theorem rebate_near (hu : Variation ν μ u) (ha : LawAt ν a) (hb : LawAt μ b)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    logRebate ν μ u t ≤ (2+2*(log 1-log t))*tailDistance ν μ := by
  have hh := variation_hat_le hu t
  have h₀ := log_distance ha hb ht.1
  have h₁ : log t*(hat u t).re ≤ |log t| * tailDistance ν μ := (le_abs_self (log t*(hat u t).re)).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hh) (abs_nonneg (log t)))
  have h₂ := mul_le_mul_of_nonneg_left ((Complex.im_le_norm _).trans hh)
    (show 0 ≤ π/2 by positivity)
  have hn := (norm_nonneg _).trans hh
  rw [abs_of_nonpos (log_nonpos ht.1.le ht.2)] at h₀ h₁
  rw [logRebate,log_one]
  linarith only [h₁,h₂,(abs_le.mp h₀).1,mul_le_mul_of_nonneg_right pi_lt_four.le hn]

end Prime

end MathPapers.OneSidedSmoothing
