module

public import VonKochPrimeError.GapExpansion

/-!
# Frequencies of the normalized gap

Integration over the logarithmic window multiplies each wave
coefficient by an explicit nonzero factor. Conjugate zeros make
the full sum real. Repeated zeros contribute repeated terms.
-/

@[expose] public section
open Real Set Filter MeasureTheory
open Complex (ZetaZeroIdx zetaZeroVal)
open scoped Topology ComplexConjugate Interval

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

def baseLevel (P : ℝ) : ℝ := 8/3 * (exp (P/2)-1)

def exponentAt (γ : ℝ) : ℂ := 1/2 - γ * Complex.I

def factor (P γ : ℝ) : ℂ :=
  (Complex.exp (exponentAt γ * P) - 1) / exponentAt γ

def gapCoeff (P : ℝ) (i : ZetaZeroIdx) : ℂ :=
  2 * waveCoeff i * factor P (ordinate i)

lemma exponentAt_re (γ : ℝ) : (exponentAt γ).re = 1/2 := by simp [exponentAt]

lemma exponentAt_ne (γ : ℝ) : exponentAt γ ≠ 0 := by
  intro h
  have he := exponentAt_re γ
  rw [h] at he
  norm_num at he

theorem factor_ne {P : ℝ} (hp : 0 < P) (γ : ℝ) : factor P γ ≠ 0 := by
  refine div_ne_zero (sub_ne_zero.mpr ?_) (exponentAt_ne γ)
  intro h
  have he := congrArg norm h
  rw [Complex.norm_exp,norm_one,Real.exp_eq_one_iff,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,exponentAt_re] at he
  linarith

theorem gapCoeff_ne {P : ℝ} (hp : 0 < P) (i : ZetaZeroIdx) : gapCoeff P i ≠ 0 := by
  have hn := Complex.zetaZeroVal_ne_zero i
  have ht := (Complex.zetaZeroVal_mem_criticalStrip i).1
  have hh : zetaZeroVal i + 1 ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  exact mul_ne_zero (mul_ne_zero (by norm_num)
    (div_ne_zero one_ne_zero (mul_ne_zero hn hh))) (factor_ne hp _)

lemma phase_conj (γ t : ℝ) : conj (phase γ t) = phase (-γ) t := by
  rw [phase,phase,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring_nf

theorem wave_real (t : ℝ) : ((wave t).re : ℂ) = wave t := by
  apply Complex.conj_eq_iff_re.mp
  rw [wave,Complex.conj_tsum]
  refine Eq.trans ?_ (Complex.zetaZeroConj.tsum_eq
    (fun i => waveCoeff i * phase (ordinate i) t))
  refine tsum_congr fun i => ?_
  simp only [map_mul,phase_conj,waveCoeff,map_div₀,map_one,map_add,ordinate,
    Complex.zetaZeroVal_zetaZeroConj,Complex.conj_im]

/-- Fubini with a common nonnegative majorant expressed as an exact
factor of the norm. This form will also apply to the Fourier means. -/
theorem integrate_series {ι : Type*} [Countable ι] {F : ι → ℝ → ℂ}
    {c : ι → ℝ} {w : ℝ → ℝ} (hc : Summable c) (hf : ∀ i, Continuous (F i))
    (h : ∀ i u, ‖F i u‖ = c i * w u) {P : ℝ} (hp : 0 ≤ P) :
    (∫ u in (0:ℝ)..P, ∑' i, F i u) = ∑' i, ∫ u in (0:ℝ)..P, F i u := by
  simp_rw [intervalIntegral.integral_of_le hp]
  refine (integral_tsum_of_summable_integral_norm
    (fun i => (hf i).integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_).symm
  simp_rw [h,integral_const_mul]
  exact hc.mul_right _

lemma shift_phase (γ t u : ℝ) :
    (exp (u/2):ℂ) * phase γ (t-u) =
      phase γ t * Complex.exp (exponentAt γ * u) := by
  rw [phase,phase,exponentAt,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
  push_cast
  ring_nf

lemma integrate_phase (P γ t : ℝ) :
    (∫ u in (0:ℝ)..P, (exp (u/2):ℂ) * phase γ (t-u)) = phase γ t * factor P γ := by
  simp_rw [shift_phase]
  rw [intervalIntegral.integral_const_mul,integral_exp_mul_complex (exponentAt_ne γ),
    Complex.ofReal_zero,mul_zero,Complex.exp_zero,factor]

theorem factor_bound {P : ℝ} (hp : 0 ≤ P) (γ : ℝ) :
    ‖factor P γ‖ ≤ 2*(exp (P/2)-1) := by
  have h := integrate_phase P γ 0
  have he : phase γ 0 = 1 := by simp [phase]
  rw [he,one_mul] at h
  rw [← h]
  refine (intervalIntegral.norm_integral_le_integral_norm hp).trans_eq ?_
  simp_rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _)]
  rw [show (fun u : ℝ => exp (u/2)) = (fun u => exp (1/2*u)) by ext u; ring_nf,
    exponential_area P (1/2) (by norm_num)]
  ring_nf

theorem gapCoeff_summable {P : ℝ} (hp : 0 ≤ P) :
    Summable fun i => ‖gapCoeff P i‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((waveCoeff_summable.mul_left 2).mul_right (2*(exp (P/2)-1)))
  intro i
  rw [gapCoeff,norm_mul,norm_mul,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (factor_bound hp _) (by positivity)

lemma mean_integral (P : ℝ) :
    (∫ u in (0:ℝ)..P, 4/3 * exp (u/2)) = baseLevel P := by
  rw [intervalIntegral.integral_const_mul,
    show (fun u : ℝ => exp (u/2)) = (fun u => exp (1/2*u)) by ext u; ring_nf,
    exponential_area P (1/2) (by norm_num),baseLevel]
  ring_nf

theorem profile_series {P : ℝ} (hp : 0 ≤ P) (t : ℝ) :
    (profile P t:ℂ) = baseLevel P +
      ∑' i, gapCoeff P i * phase (ordinate i) t := by
  let _ := countable_indices
  let F (i : ZetaZeroIdx) (u : ℝ) :=
    (2 * waveCoeff i) * ((exp (u/2):ℂ) * phase (ordinate i) (t-u))
  have hf (i : ZetaZeroIdx) : Continuous (F i) :=
    continuous_const.mul (Continuous.mul (by fun_prop)
      ((phase_continuous _).comp (continuous_const.sub continuous_id)))
  have hn (i : ZetaZeroIdx) (u : ℝ) : ‖F i u‖ = 2 * ‖waveCoeff i‖ * exp (u/2) := by
    simp only [F,norm_mul,Complex.norm_ofNat,phase_norm,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  have he (u : ℝ) :
      ((shape t u - 4/3 * exp (u/2):ℝ):ℂ) = ∑' i, F i u := by
    have hh (i : ZetaZeroIdx) : F i u =
        (2 * (exp (u/2):ℂ)) * (waveCoeff i * phase (ordinate i) (t-u)) := by unfold F; ring
    simp_rw [hh]
    rw [tsum_mul_left,← show wave (t-u) = ∑' i, waveCoeff i * phase (ordinate i) (t-u)
      from rfl,shape]
    push_cast
    rw [wave_real]
    ring
  have hi (i : ZetaZeroIdx) :
      (∫ u in (0:ℝ)..P, F i u) = gapCoeff P i * phase (ordinate i) t := by
    unfold F gapCoeff
    rw [intervalIntegral.integral_const_mul,integrate_phase]
    ring
  rw [← sub_eq_iff_eq_add',profile,← mean_integral,← Complex.ofReal_sub,
    ← intervalIntegral.integral_sub ((shape_continuous t).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun u : ℝ => 4/3 * exp (u/2))).intervalIntegrable _ _),
    ← intervalIntegral.integral_ofReal]
  simp_rw [he]
  rw [integrate_series (waveCoeff_summable.mul_left 2) hf hn hp]
  exact tsum_congr hi

theorem profile_continuous {P : ℝ} (hp : 0 ≤ P) : Continuous (profile P) := by
  have h : Continuous (fun t => ∑' i, gapCoeff P i * phase (ordinate i) t) :=
    continuous_tsum (fun i => continuous_const.mul (phase_continuous (ordinate i)))
      (gapCoeff_summable hp) (fun i t => by rw [norm_mul,phase_norm,mul_one])
  refine (Complex.continuous_re.comp (continuous_const.add h :
    Continuous (fun t => (baseLevel P:ℂ) + ∑' i, gapCoeff P i * phase (ordinate i) t))).congr ?_
  intro t
  rw [Function.comp_apply,Pi.add_apply,← profile_series hp,Complex.ofReal_re]

end
end MathPapers.VonKochPrimeError.Single
