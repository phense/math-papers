module

public import OneSidedSmoothing.ResponseUnique

/-!
# Sine area of a one-sided test from the Abel kernel
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

open HalfLog (impulse impulse_transform impulse_both)

variable {v : ℝ → ℝ} {a : ℝ}

def sineArea (v : ℝ → ℝ) := ∫ t in Ioi 0, (hat v t).im

def sineWeighting (a : ℝ) (t : ℝ) : ℂ := Complex.I * impulse a t

theorem sine_back (ha : 0 < a) (x : ℝ) :
    2*π * back (sineWeighting a) x = x/(a^2+x^2) := by
  have he : (∫ t, wave (-t) x * sineWeighting a t) =
      Complex.I * hat (impulse a) (-x) := by
    rw [hat,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have hx : wave (-t) x = wave (-x) t := by unfold wave;push_cast;ring_nf
    dsimp only
    rw [hx,sineWeighting,mul_left_comm]
  rw [back,mul_div_cancel₀ _ (by positivity),he,impulse_transform ha,← mul_div_assoc,
    mul_one,Complex.div_re]
  simp [Complex.normSq_apply,sq]

theorem abel_sine (hv : Integrable v) (ha : 0 < a) :
    (∫ t in Ioi 0, exp (-a*t)*(hat v t).im) = ∫ x, x/(a^2+x^2)*v x := by
  have hh : Integrable (sineWeighting a) := (impulse_both ha).l1.ofReal.const_mul _
  have he := hat_pair hh hv
  have hi (t : ℝ) : (conj (sineWeighting a t) * hat v t).re =
      (Ioi (0:ℝ)).indicator (fun t ↦ exp (-a*t)*(hat v t).im) t := by
    by_cases h : 0 < t <;> simp [sineWeighting,impulse,h,Complex.mul_re,Complex.mul_im,-Complex.ofReal_exp]
  simp only [hi,integral_indicator measurableSet_Ioi] at he
  rw [he,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [← mul_assoc,sine_back ha])

theorem sine_area (hv : Direction v) (hi : Integrable (fun x ↦ v x / x)) :
    sineArea v = ∫ x, v x / x := by
  have hz : Tendsto (fun a : ℝ ↦ a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun a ↦ ∫ t in Ioi 0, exp (-a*t)*(hat v t).im)
      (𝓝[>] 0) (𝓝 (sineArea v)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hv.fourier.im.norm.integrableOn ?_
    · have hc := continuous_hat hv.l1
      exact Eventually.of_forall fun _ ↦ by apply Measurable.aestronglyMeasurable; fun_prop
    · filter_upwards [small_cells] with a ha
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.1.le) (le_of_lt ht)))
    · exact ae_of_all _ fun t ↦ by
        simpa only [neg_zero,zero_mul,Real.exp_zero,one_mul,Function.comp_def] using
          (Real.continuous_exp.continuousAt.tendsto.comp (hz.neg.mul_const t)).mul_const (hat v t).im
  have hs : Tendsto (fun a ↦ ∫ x, x/(a^2+x^2)*v x) (𝓝[>] 0) (𝓝 (∫ x, v x / x)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi.norm ?_
    · exact Eventually.of_forall fun _ ↦
        AEStronglyMeasurable.mul (by apply Measurable.aestronglyMeasurable;fun_prop)
          hv.l1.aestronglyMeasurable
    · filter_upwards [small_cells] with a ha
      refine ae_of_all _ fun x ↦ ?_
      have he : x/(a^2+x^2)*v x = (x^2/(a^2+x^2))*(v x/x) := by
        by_cases hx : x = 0
        · simp [hx]
        · have := ha.1
          field_simp
      rw [he,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ x^2/(a^2+x^2))]
      exact mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀
        (le_add_of_nonneg_left (sq_nonneg _)) (by positivity))
    · refine ae_of_all _ fun x ↦ ?_
      by_cases hx : x = 0
      · simp [hx]
      have ht' := (tendsto_const_nhds (x := x)).div ((hz.pow 2).add_const (x^2)) (by positivity)
      convert ht'.mul_const (v x) using 2
      simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
      field_simp
  exact tendsto_nhds_unique (ht.congr' (small_cells.mono fun _ ha ↦ abel_sine hv.l1 ha.1)) hs

end Response

end MathPapers.OneSidedSmoothing
