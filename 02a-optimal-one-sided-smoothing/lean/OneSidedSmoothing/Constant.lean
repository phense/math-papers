module

public import OneSidedSmoothing.Transport

/-!
# A one-parameter lower envelope for the log-weighted cost
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {μ ν : Measure ℝ} {a b d M : ℝ} {p : ℝ → ℝ}

def floorKernel (μ : Measure ℝ) (d t : ℝ) := max 0 (logKernel μ t - |d| * |log t|)

def floorCost (μ : Measure ℝ) (d : ℝ) := ∫ t in Ioi 0, floorKernel μ d t

theorem floor_le (hμ : LawAt μ a) (hν : LawAt ν b) (hd : tailDistance μ ν ≤ d)
    {t : ℝ} (ht : 0 < t) : floorKernel μ d t ≤ logKernel ν t := by
  have := hν.1
  refine max_le (logKernel_nonneg ν ht) ?_
  have h : |kernel μ t - kernel ν t| ≤ |d| := by
    rw [kernel,kernel,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos ht,
      div_le_iff₀ ht,mul_comm]
    exact (amplitude_distance hμ hν ht).trans (mul_le_mul_of_nonneg_left
      (hd.trans (le_abs_self d)) ht.le)
  rw [sub_le_comm, logKernel,logKernel,← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul,mul_comm |d|]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem floor_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (d : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), ‖floorKernel μ d t‖ ≤ logKernel μ t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [floorKernel,Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le (logKernel_nonneg μ ht) (sub_le_self _ (by positivity))

theorem floor_measurable (μ : Measure ℝ) [IsProbabilityMeasure μ] (d : ℝ) :
    Measurable (floorKernel μ d) :=
  measurable_const.max ((Real.measurable_log.mul (kernel_measurable μ)).sub
    (measurable_const.mul (continuous_abs.measurable.comp Real.measurable_log)))

theorem floor_limit (hf : Test (amplitude μ) M) [IsProbabilityMeasure μ] :
    Tendsto (floorCost μ) (𝓝 0) (𝓝 (K μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (logKernel μ)
    (Eventually.of_forall fun d ↦ (floor_measurable μ d).aestronglyMeasurable)
    (Eventually.of_forall (floor_bound μ)) hf.log_integrable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hc : Continuous (fun d ↦ floorKernel μ d t) := by unfold floorKernel; fun_prop
  simpa only [floorKernel,abs_zero,zero_mul,sub_zero,max_eq_right (logKernel_nonneg μ ht)]
    using hc.tendsto 0

theorem floor_lower (hp : Best p) (hμ : LawAt μ a) (ha : 0 < a) (hf : Test (amplitude μ) M)
    (hd : penalty μ a ≤ d^2) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) :
    floorCost (optimizer p 1) (10000000*d) ≤ K μ := by
  have hl := (hp.1.optimizer_law zero_lt_one).1
  have := hl.1
  have := hμ.1
  have ht := penalty_distance hp hμ ha (hf.finite hμ) hd hd₀ hd₁
  rw [tail_symm] at ht
  exact integral_mono_ae ((optimizer_test hp).log_integrable.mono'
      (floor_measurable _ _).aestronglyMeasurable (floor_bound _ _)) hf.log_integrable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx ↦ floor_le hl hμ ht hx)

/-- Uniform lower bound through the constant term. No uniform tail
estimate on the log-weighted costs of the competitors is assumed. -/
theorem penalty_absorbs (hp : Best p) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ {μ : Measure ℝ} {a M : ℝ}, LawAt μ a → 0 < a →
      Test (amplitude μ) M → 2*K (optimizer p 1) - ε ≤ z*penalty μ a + 2*K μ := by
  have := (hp.1.optimizer_law zero_lt_one).1.1
  have hh : Tendsto (fun d : ℝ ↦ 10000000*d) (𝓝[>] 0) (𝓝 0) := by
    have hh := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
      (tendsto_id (x := 𝓝 (0 : ℝ)))).const_mul (10000000 : ℝ)
    rw [mul_zero] at hh
    exact hh
  have hl := (floor_limit (optimizer_test hp)).comp hh
  obtain ⟨d,hde,hd,hd'⟩ := ((hl.eventually (Ioi_mem_nhds
    (show K (optimizer p 1) - ε/2 < K (optimizer p 1) by linarith))).and
      (Ioc_mem_nhdsGT zero_lt_one)).exists
  change K (optimizer p 1) - ε/2 < floorCost (optimizer p 1) (10000000*d) at hde
  filter_upwards [eventually_ge_atTop (2*K (optimizer p 1)/d^2),eventually_ge_atTop 0]
    with z hz hz'
  intro μ a M hμ ha hf
  have := hμ.1
  by_cases hk : penalty μ a ≤ d^2
  · have hn := mul_nonneg hz' (penalty_nonneg hμ ha (hf.finite hμ))
    linarith [floor_lower hp hμ ha hf hk hd.le hd']
  · rw [div_le_iff₀ (by positivity : 0 < d^2)] at hz
    linarith [K_nonneg μ,mul_le_mul_of_nonneg_left (le_of_not_ge hk) hz']

end Prime

end MathPapers.OneSidedSmoothing
