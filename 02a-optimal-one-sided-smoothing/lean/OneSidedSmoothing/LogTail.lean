module

public import OneSidedSmoothing.Transport

/-!
# Quantitative truncation of the second logarithmic shape functional
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {μ ν : Measure ℝ} {a b T M : ℝ}

theorem log_tail_integral (hT : 1 ≤ T) :
    (∫ t in Ioi T, log t / t^2) = (1+log T)/T := by
  have ht := zero_lt_one.trans_le hT
  let F (t : ℝ) := -((1 + log t)/t)
  have hc : ContinuousAt F T := by unfold F; fun_prop (disch := exact ht.ne')
  have hd (t : ℝ) (h : t ∈ Ioi T) : HasDerivAt F (log t / t^2) t := by
    have hu := ht.trans h
    convert (((hasDerivAt_log hu.ne').const_add 1).div (hasDerivAt_id' t) hu.ne').neg using 1
    field_simp
    ring
  have hi := log_div_sq_integrable.mono_set (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hT))
  have hl : Tendsto F atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).add (isLittleO_log_id_atTop.tendsto_div_nhds_zero)
    simpa only [F,add_div,one_div,id_eq,add_zero,neg_zero] using h.neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt hd hi hl]
  simp [F]

theorem Test.log_tail (hf : Test (amplitude μ) M) (hT : 1 ≤ T)
    [IsProbabilityMeasure μ] :
    |∫ t in Ioi T, logKernel μ t| ≤ M * ((1+log T)/T) := by
  have hi := log_div_sq_integrable.mono_set (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hT))
  rw [← log_tail_integral hT,← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.const_mul M) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hu := hT.trans_lt (mem_Ioi.mp ht)
  have hv := zero_lt_one.trans hu
  rw [Real.norm_of_nonneg (logKernel_nonneg μ hv),logKernel,kernel,ite_eq_right
    (not_le.mpr hu),sub_zero]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hf.decay t hv) hv.le)
    (log_nonneg hu.le)).trans_eq ?_
  ring

def partialK (μ : Measure ℝ) (T : ℝ) := ∫ t in Ioc 0 T, logKernel μ t

theorem log_distance (ha : LawAt μ a) (hb : LawAt ν b) {t : ℝ} (ht : 0 < t) :
    |logKernel μ t - logKernel ν t| ≤ |log t| * tailDistance μ ν := by
  rw [logKernel,logKernel,← mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [kernel,kernel,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos ht,
    div_le_iff₀ ht,mul_comm]
  exact amplitude_distance ha hb ht

theorem partialK_distance (ha : LawAt μ a) (hb : LawAt ν b) (hT : 1 ≤ T)
    (hf : IntegrableOn (logKernel ν) (Ioc 0 T)) :
    |partialK μ T - partialK ν T| ≤ T*(1+log T)*tailDistance μ ν := by
  have h := ha.1
  have h' := hb.1
  have ht := zero_lt_one.trans_le hT
  have hl := log_nonneg hT
  have hc : IntegrableOn (fun _ ↦ log T) (Ioc (0 : ℝ) T) :=
    integrableOn_const (by rw [Real.volume_Ioc];finiteness)
  obtain ⟨hi,he⟩ := log_band ht
  have hh := (hc.add hi).mul_const (tailDistance μ ν)
  have hd : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      ‖logKernel μ t - logKernel ν t‖ ≤ (log T + (log T - log t))*tailDistance μ ν := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    rw [Real.norm_eq_abs]
    refine (log_distance ha hb ht'.1).trans (mul_le_mul_of_nonneg_right ?_
      (integral_nonneg (fun _ ↦ abs_nonneg _)))
    rw [abs_le]
    constructor <;> linarith [log_le_log ht'.1 ht'.2]
  have hi' : IntegrableOn (fun t ↦ logKernel μ t - logKernel ν t) (Ioc 0 T) :=
    hh.mono' (((Real.measurable_log.mul (kernel_measurable μ)).sub
      (Real.measurable_log.mul (kernel_measurable ν))).aestronglyMeasurable) hd
  have hf' : IntegrableOn (logKernel μ) (Ioc 0 T) := by
    simpa only [Pi.add_def,sub_add_cancel] using hi'.add hf
  unfold partialK
  rw [← integral_sub hf' hf,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hh hd).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_mul_const,integral_add hc hi,he,setIntegral_const,Real.volume_real_Ioc,
    sub_zero,max_eq_left ht.le,smul_eq_mul]
  ring

theorem Test.truncate_K (hf : Test (amplitude ν) M) (ha : LawAt μ a) (hb : LawAt ν b)
    (hT : 1 ≤ T) :
    |partialK μ T - K ν| ≤ T*(1+log T)*tailDistance μ ν + M*((1+log T)/T) := by
  have := hb.1
  have hi : IntegrableOn (logKernel ν) (Ioc 0 T) := hf.log_integrable.mono_set Ioc_subset_Ioi_self
  have ht := (zero_lt_one.trans_le hT).le
  have hi' := hf.log_integrable.mono_set (Ioi_subset_Ioi ht)
  rw [K,← Ioc_union_Ioi_eq_Ioi ht,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    hi hi',← sub_sub]
  exact (abs_sub _ _).trans (add_le_add (partialK_distance ha hb hT hi) (hf.log_tail hT))

end Prime

end MathPapers.OneSidedSmoothing
