module

public import VonKochPrimeError.GapFourier

/-!
# Strict bounds for the sign threshold

Positivity of the profile above its infimum controls every Fourier
coefficient by the distance from the mean to the infimum.
A single nonzero frequency rules out equality.
-/

@[expose] public section
open Real Set Filter MeasureTheory
open Complex (ZetaZeroIdx zetaZeroVal)
open scoped Topology Interval

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

def excess (q t : ℝ) : ℂ := ((profile (log q) t - threshold q : ℝ):ℂ)

lemma fourier_excess {q : ℝ} (hq : 1 < q) (w T : ℝ) :
    fourier (excess q) w T = fourier (centered (log q)) w T +
      ((baseLevel (log q) - threshold q : ℝ):ℂ) * phaseMean (-w) T := by
  let c : ℂ := ((baseLevel (log q) - threshold q : ℝ):ℂ)
  have he (t : ℝ) : excess q t * phase (-w) t =
      centered (log q) t * phase (-w) t + c * phase (-w) t := by
    unfold excess centered c
    push_cast
    ring
  have hc : Continuous (centered (log q)) :=
    (Complex.continuous_ofReal.comp (profile_continuous (log_pos hq).le)).sub continuous_const
  have hh : Continuous (fun u : ℝ => T+T*u) := by fun_prop
  have h₁ : Continuous (fun u => centered (log q) (T+T*u) * phase (-w) (T+T*u)) :=
    (hc.mul (phase_continuous (-w))).comp hh
  have h₂ : Continuous (fun u => c * phase (-w) (T+T*u)) :=
    (continuous_const.mul (phase_continuous (-w))).comp hh
  unfold fourier phaseMean
  simp_rw [he]
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]

lemma excess_mean {q : ℝ} (hq : 1 < q) :
    Tendsto (fun T => (fourier (excess q) 0 T).re) atTop
      (𝓝 (baseLevel (log q) - threshold q)) := by
  have h := (fourier_profile (log_pos hq).le 0).add_const
    ((baseLevel (log q) - threshold q : ℝ):ℂ)
  rw [atom_zero,zero_add] at h
  simp_rw [fourier_excess hq,neg_zero,phaseMean_zero,mul_one]
  exact Complex.continuous_re.continuousAt.tendsto.comp h

lemma excess_norm (rh : RiemannHypothesis) {q : ℝ} (hq : 1 < q) (w T : ℝ) :
    ‖fourier (excess q) w T‖ ≤ (fourier (excess q) 0 T).re := by
  have he (t : ℝ) : ‖excess q t‖ = profile (log q) t - threshold q := by
    rw [excess,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (sub_nonneg.mpr (threshold_le rh hq t))]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
  simp_rw [norm_mul,phase_norm,mul_one,he]
  have hz (t : ℝ) : phase (-0) t = 1 := by simp [phase]
  simp only [fourier,hz,mul_one,excess,intervalIntegral.integral_ofReal,Complex.ofReal_re]

theorem threshold_atom (rh : RiemannHypothesis) {q w : ℝ} (hq : 1 < q) (hw : w ≠ 0) :
    threshold q + ‖atom (log q) w‖ ≤ baseLevel (log q) := by
  have h := (fourier_profile (log_pos hq).le w).add
    ((phaseMean_limit (neg_ne_zero.mpr hw)).const_mul
      ((baseLevel (log q) - threshold q : ℝ):ℂ))
  rw [mul_zero,add_zero] at h
  have he : Tendsto (fourier (excess q) w) atTop (𝓝 (atom (log q) w)) :=
    h.congr' (Eventually.of_forall fun _ => (fourier_excess hq _ _).symm)
  exact (le_sub_iff_add_le'.mp (le_of_tendsto_of_tendsto' he.norm (excess_mean hq)
    (excess_norm rh hq w)))

theorem threshold_lt_average (rh : RiemannHypothesis) {q : ℝ} (hq : 1 < q) :
    threshold q < 8/3 * (√q - 1) := by
  have hn : Nonempty ZetaZeroIdx := by
    by_contra! h
    have := zero_square_mass rh
    rw [tsum_empty] at this
    exact Complex.ramanujanTau_pos.ne this
  obtain ⟨i⟩ := hn
  have hi := (Complex.zetaZeroVal_mem_criticalStrip i).2.2
  rw [Complex.zetaZeroVal_def] at hi
  have hh := threshold_atom rh hq hi
  rw [baseLevel,exp_half,exp_log (by linarith : 0 < q)] at hh
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (norm_pos_iff.mpr
    (atom_ne rh (log_pos hq) i.1))) hh

end
end MathPapers.VonKochPrimeError.Single
