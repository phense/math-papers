module

public import VonKochPrimeError.GapThreshold
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Reading a frequency of the gap

The mean is over the logarithmic interval [T,2T]. Its normalized
length is one after the substitution t = T + Tu. A single frequency
survives the limit, including all its copies in the zero index.
-/

@[expose] public section
open Real Set Filter MeasureTheory
open Complex (ZetaZeroIdx zetaZeroVal)
open scoped Topology Interval

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

def fourier (f : ℝ → ℂ) (w T : ℝ) : ℂ :=
  ∫ u in (0:ℝ)..1, f (T+T*u) * phase (-w) (T+T*u)

def phaseMean (γ T : ℝ) : ℂ := ∫ u in (0:ℝ)..1, phase γ (T+T*u)

def atom (P w : ℝ) : ℂ :=
  ∑' i, if ordinate i = w then gapCoeff P i else 0

def centered (P t : ℝ) : ℂ := (profile P t:ℂ) - baseLevel P

lemma phase_diff (γ w t : ℝ) :
    phase γ t * phase (-w) t = phase (γ-w) t := by
  rw [phase,phase,phase,← Complex.exp_add]
  push_cast
  ring_nf

lemma phaseMean_bound (γ T : ℝ) : ‖phaseMean γ T‖ ≤ 1 := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (fun u _ => le_of_eq (phase_norm γ (T+T*u)))).trans_eq ?_
  norm_num

lemma phaseMean_zero (T : ℝ) : phaseMean 0 T = 1 := by
  simp [phaseMean,phase]

theorem phaseMean_decay {γ T : ℝ} (hγ : γ ≠ 0) (hT : 0 < T) :
    ‖phaseMean γ T‖ ≤ 2/|γ|/T := by
  let c : ℂ := ((γ*T:ℝ):ℂ) * Complex.I
  have hc : c ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hγ hT.ne')) Complex.I_ne_zero
  have he (u : ℝ) : phase γ (T+T*u) = phase γ T * Complex.exp (c*u) := by
    rw [phase_add]
    unfold phase c
    push_cast
    ring_nf
  unfold phaseMean
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,integral_exp_mul_complex hc,Complex.ofReal_one,
    Complex.ofReal_zero,mul_zero,mul_one,Complex.exp_zero,norm_mul,phase_norm,one_mul,norm_div]
  have hb : ‖Complex.exp c - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have hh : ‖Complex.exp c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [hh,norm_one]
    norm_num
  refine (div_le_div_of_nonneg_right hb (norm_nonneg _)).trans_eq ?_
  unfold c
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hT]
  ring

theorem phaseMean_limit {γ : ℝ} (hγ : γ ≠ 0) : Tendsto (phaseMean γ) atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x := 2/|γ|)).div_atTop (tendsto_id (α := ℝ))
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact phaseMean_decay hγ hT

lemma atom_summable {P : ℝ} (hp : 0 ≤ P) (w : ℝ) :
    Summable fun i => if ordinate i = w then gapCoeff P i else 0 := by
  refine Summable.of_norm_bounded (gapCoeff_summable hp) fun i => ?_
  split_ifs
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

theorem atom_zero (P : ℝ) : atom P 0 = 0 := by
  have hn (i : ZetaZeroIdx) : ordinate i ≠ 0 := (Complex.zetaZeroVal_mem_criticalStrip i).2.2
  simp [atom,hn]

theorem fourier_series {P : ℝ} (hp : 0 ≤ P) (w T : ℝ) :
    fourier (centered P) w T =
      ∑' i, gapCoeff P i * phaseMean (ordinate i - w) T := by
  let _ := countable_indices
  let F (i : ZetaZeroIdx) (u : ℝ) :=
    gapCoeff P i * phase (ordinate i - w) (T+T*u)
  have hc (i : ZetaZeroIdx) : Continuous (F i) :=
    continuous_const.mul ((phase_continuous _).comp (by fun_prop))
  have hn (i : ZetaZeroIdx) (u : ℝ) : ‖F i u‖ = ‖gapCoeff P i‖ * (fun _ : ℝ => (1:ℝ)) u := by
    unfold F
    rw [norm_mul,phase_norm]
  have he (u : ℝ) : centered P (T+T*u) * phase (-w) (T+T*u) = ∑' i, F i u := by
    rw [centered,profile_series hp,add_sub_cancel_left,← tsum_mul_right]
    refine tsum_congr fun i => ?_
    rw [mul_assoc,phase_diff]
  unfold fourier
  simp_rw [he]
  rw [integrate_series (gapCoeff_summable hp) hc hn zero_le_one]
  exact tsum_congr fun i => intervalIntegral.integral_const_mul _ _

theorem fourier_profile {P : ℝ} (hp : 0 ≤ P) (w : ℝ) :
    Tendsto (fourier (centered P) w) atTop (𝓝 (atom P w)) := by
  have he := fun T => fourier_series hp w T
  rw [funext he,atom]
  refine tendsto_tsum_of_dominated_convergence (gapCoeff_summable hp) (fun i => ?_)
    (Eventually.of_forall fun T i => ?_)
  · split_ifs with h
    · simp [h,phaseMean_zero]
    · simpa only [mul_zero] using
        (phaseMean_limit (sub_ne_zero.mpr h)).const_mul (gapCoeff P i)
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (phaseMean_bound _ _)

/-- The factor for one copy, before summing the multiplicity. -/
def singleAtom (P : ℝ) (ρ : ℂ) : ℂ :=
  2 * (1/(ρ*(ρ+1))) * factor P ρ.im

theorem atom_mult (rh : RiemannHypothesis) {P : ℝ} (hp : 0 ≤ P)
    (ρ : Complex.ZetaZeroSupport) :
    atom P (ρ:ℂ).im = (Complex.zetaZeroMult ρ : ℂ) * singleAtom P ρ := by
  let w := (ρ:ℂ).im
  let F (i : ZetaZeroIdx) := if ordinate i = w then gapCoeff P i else 0
  have hs : Summable F := atom_summable hp w
  have hr (s : Complex.ZetaZeroSupport) : (s:ℂ).re = 1/2 :=
    by simpa only [Complex.zetaZeroVal_def] using
        Complex.zetaZeroVal_re_eq_half_of_rh rh ⟨s,⟨0,Complex.zetaZeroMult_pos s⟩⟩
  have hn (s : Complex.ZetaZeroSupport) (h : s ≠ ρ) : (s:ℂ).im ≠ w :=
    fun he => h (Subtype.ext (Complex.ext ((hr s).trans (hr ρ).symm) he))
  change (∑' i, F i) = _
  rw [hs.tsum_sigma,tsum_eq_single ρ]
  · have he (j : Fin (Complex.zetaZeroMult ρ)) : F ⟨ρ,j⟩ = singleAtom P ρ :=
      by simp [F,ordinate,w,Complex.zetaZeroVal_def,gapCoeff,waveCoeff,singleAtom]
    simp_rw [he]
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  · intro s h
    have he (j : Fin (Complex.zetaZeroMult s)) : F ⟨s,j⟩ = 0 :=
      by simp [F,ordinate,Complex.zetaZeroVal_def,hn s h]
    simp only [he,tsum_zero]

theorem atom_ne (rh : RiemannHypothesis) {P : ℝ} (hp : 0 < P)
    (ρ : Complex.ZetaZeroSupport) : atom P (ρ:ℂ).im ≠ 0 := by
  rw [atom_mult rh hp.le]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Complex.zetaZeroMult_pos ρ).ne')
    (by simpa only [gapCoeff,waveCoeff,ordinate,Complex.zetaZeroVal_def,singleAtom] using
      gapCoeff_ne hp ⟨ρ,⟨0,Complex.zetaZeroMult_pos ρ⟩⟩)

/-- The zero frequency has already been removed by centering. -/
theorem atom_iff_zero (rh : RiemannHypothesis) {P : ℝ} (hp : 0 < P) (w : ℝ) :
    atom P w ≠ 0 ↔ riemannZeta (1/2 + w*Complex.I) = 0 := by
  let s : ℂ := 1/2 + w*Complex.I
  have hr : s.re = 1/2 := by simp [s]
  have h₁ : s ≠ 1 := by intro h; rw [h] at hr; norm_num at hr
  have hh := Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero
    (by linarith : 0 < s.re) h₁
  rw [← hh]
  constructor
  · intro h
    by_contra ht
    have hn (i : ZetaZeroIdx) : ordinate i ≠ w := by
      intro he
      apply ht
      have := Complex.zetaEntireCompletion_zetaZeroVal i
      rw [zero_split rh i,he] at this
      exact this
    exact h (by simp [atom,hn])
  · intro hz
    let ρ : Complex.ZetaZeroSupport :=
      ⟨s,(Complex.divisor_zetaEntireCompletion_ne_zero_iff s).mpr hz⟩
    have he : (ρ:ℂ).im = w := by change s.im = w; simp [s]
    rw [← he]
    exact atom_ne rh hp ρ

end
end MathPapers.VonKochPrimeError.Single
