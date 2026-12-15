module

public import SignedAbelRemainder.Resonance

/-! # Mean on the logarithmic interval and its values on the orbit characters -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

open VonKochPrimeError.Single
open Complex (ZetaZeroIdx zetaZeroVal)
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Expectation for uniform time u on [log 2, U], used only for U > log 2. -/
def timeMean (f : ℝ → E) (U : ℝ) : E := (U-b)⁻¹ • ∫ u in b..U, f u

lemma mean_add {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g) (U : ℝ) :
    timeMean (fun t ↦ f t + g t) U = timeMean f U + timeMean g U := by
  rw [timeMean,intervalIntegral.integral_add (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _),smul_add]
  rfl

lemma mean_sub {f g : ℝ → E} {U : ℝ} (hf : IntervalIntegrable f volume b U)
    (hg : IntervalIntegrable g volume b U) :
    timeMean (fun t ↦ f t - g t) U = timeMean f U - timeMean g U := by
  rw [timeMean,intervalIntegral.integral_sub hf hg,smul_sub]
  rfl

lemma mean_bound {f : ℝ → E} {U C : ℝ} (hu : b < U)
    (h : ∀ t ∈ Ioc b U, ‖f t‖ ≤ C) : ‖timeMean f U‖ ≤ C := by
  have hp := sub_pos.mpr hu
  rw [timeMean,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp,mul_comm]
  simpa only [abs_of_pos hp] using intervalIntegral.norm_integral_le_of_norm_le_const
    (f := f) (a := b) (b := U) (C := C) (by rwa [uIoc_of_le hu.le])

lemma inv_length_zero : Tendsto (fun U : ℝ ↦ (U-b)⁻¹) atTop (𝓝 0) := by
  simp only [sub_eq_add_neg]
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id)

lemma phase_primitive {w : ℝ} (hw : w ≠ 0) (U : ℝ) :
    (∫ t in b..U, phase w t) =
      (phase w U - phase w b) / ((w:ℂ)*Complex.I) := by
  have he (t : ℝ) : phase w t = Complex.exp (((w:ℂ)*Complex.I) * (t:ℂ)) := by
    rw [phase,Complex.ofReal_mul,mul_right_comm]
  simp_rw [he]
  exact integral_exp_mul_complex (mul_ne_zero (Complex.ofReal_ne_zero.mpr hw) Complex.I_ne_zero)

lemma phase_average (w : ℝ) :
    Tendsto (timeMean (phase w)) atTop (𝓝 (if w = 0 then 1 else 0)) := by
  by_cases hw : w = 0
  · subst w
    rw [ite_eq_left rfl]
    refine (tendsto_const_nhds (x := (1:ℂ))).congr' ?_
    · filter_upwards [eventually_gt_atTop b] with U hU
      simp only [timeMean,phase,zero_mul,Complex.ofReal_zero,Complex.exp_zero,
        intervalIntegral.integral_const,smul_smul,inv_mul_cancel₀ (sub_pos.mpr hU).ne',one_smul]
  rw [ite_eq_right hw]
  apply IsBigO.trans_tendsto _ inv_length_zero
  apply IsBigO.of_bound (2 / |w|)
  filter_upwards with U
  rw [timeMean,norm_smul,phase_primitive hw,norm_div,norm_mul,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs w,mul_one,mul_comm]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (abs_nonneg _))
    (norm_nonneg _)
  simpa only [phase_norm,one_add_one_eq_two] using norm_sub_le (phase w U) (phase w b)

theorem mean_character {f : K → ℂ} {w : ℝ} (hf : HasFrequency f w) (hc : Continuous f) :
    Tendsto (timeMean (f ∘ orbit)) atTop (𝓝 (∫ z, f z ∂haarK)) := by
  rw [hf.integral hc,show f ∘ orbit = phase w from funext hf]
  exact phase_average w

end
end MathPapers.SignedAbel
