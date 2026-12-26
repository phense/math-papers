module

public import OneSidedSmoothing.LogBand
public import OneSidedSmoothing.ZeroSum

/-!
# The second logarithmic shape functional and the moving origin
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

def amplitude (μ : Measure ℝ) (t : ℝ) := ‖charFun μ t‖

def logKernel (μ : Measure ℝ) (t : ℝ) := log t * kernel μ t
def K (μ : Measure ℝ) := ∫ t in Ioi 0, logKernel μ t

variable {μ : Measure ℝ} {a M h : ℝ}

theorem logKernel_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t) :
    0 ≤ logKernel μ t := by
  unfold logKernel kernel
  by_cases h : t ≤ 1
  · rw [ite_eq_left h]
    exact mul_nonneg_of_nonpos_of_nonpos (log_nonpos ht.le h)
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (norm_charFun_le_one _)) ht.le)
  · rw [ite_eq_right h,sub_zero]
    exact mul_nonneg (log_nonneg (le_of_not_ge h)) (div_nonneg (norm_nonneg _) ht.le)

theorem K_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] : 0 ≤ K μ :=
  setIntegral_nonneg measurableSet_Ioi (fun _ ht ↦ logKernel_nonneg μ ht)

theorem kernel_measurable (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable (kernel μ) := by
  unfold kernel
  exact (continuous_charFun.measurable.norm.sub
    (Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_const measurable_const)).div measurable_id

theorem Test.kernel_small (hf : Test (amplitude μ) M) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    |kernel μ t| ≤ M := by
  rw [kernel, ite_eq_left ht.2, abs_div, abs_of_pos ht.1,div_le_iff₀ ht.1]
  change |amplitude μ t - 1| ≤ _
  simpa only [hf.zero,sub_zero,abs_of_pos ht.1] using hf.lip t 0

theorem Test.finite (hf : Test (amplitude μ) M) (hμ : LawAt μ a) : FiniteCost μ := by
  have := hμ.1
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : -(2:ℝ) < -1) zero_lt_one
  rw [hμ.finite_iff]
  refine (hi.const_mul M).mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := zero_lt_one.trans (mem_Ioi.mp ht)
  rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) ht'.le),rpow_neg ht'.le,rpow_two]
  refine (div_le_div_of_nonneg_right (hf.decay t ht') ht'.le).trans_eq ?_
  ring

theorem Test.log_integrable (hf : Test (amplitude μ) M) [IsProbabilityMeasure μ] :
    IntegrableOn (logKernel μ) (Ioi 0) := by
  have hm := Real.measurable_log.mul (kernel_measurable μ)
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1),integrableOn_union]
  constructor
  · refine ((log_at_zero zero_lt_one).abs.mul_const M).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs,logKernel,abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.kernel_small ht) (abs_nonneg _)
  · have hi := log_div_sq_integrable.mono_set Ioi_subset_Ici_self
    refine (hi.const_mul M).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' := zero_lt_one.trans (mem_Ioi.mp ht)
    change ‖logKernel μ t‖ ≤ _
    rw [Real.norm_of_nonneg (logKernel_nonneg μ ht'),logKernel,kernel,ite_eq_right
      (not_le.mpr (mem_Ioi.mp ht)),sub_zero]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hf.decay t ht') ht'.le)
      (log_nonneg (mem_Ioi.mp ht).le)).trans_eq ?_
    ring

def shifted (μ : Measure ℝ) (h t : ℝ) := logKernel μ t - log h * kernel μ t

theorem Test.shifted_integral (hf : Test (amplitude μ) M) (hμ : LawAt μ a) (h : ℝ) :
    IntegrableOn (shifted μ h) (Ioi 0) ∧
    (∫ t in Ioi 0, shifted μ h t) = K μ - log h * J μ := by
  have := hμ.1
  have hi := hf.log_integrable
  have hj := (hf.finite hμ).const_mul (log h)
  exact ⟨hi.sub hj, by unfold shifted; rw [integral_sub hi hj,integral_const_mul]; rfl⟩

theorem Test.near_threshold (hf : Test (amplitude μ) M) (hh : 0 < h) (hh' : h ≤ 1) :
    |∫ t in Ioc 0 h, shifted μ h t| ≤ M*h := by
  have hi := (log_band hh).1
  rw [← (show (∫ t in Ioc 0 h, M * (log h-log t)) = M*h by
    rw [integral_const_mul,(log_band hh).2]), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.const_mul M) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' := ht.2.trans hh'
  rw [shifted,logKernel, ← sub_mul,Real.norm_eq_abs,abs_mul,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (log_le_log ht.1 ht.2)),mul_comm]
  exact mul_le_mul_of_nonneg_right (hf.kernel_small ⟨ht.1,ht'⟩)
    (sub_nonneg.mpr (log_le_log ht.1 ht.2))

end Prime

end MathPapers.OneSidedSmoothing
