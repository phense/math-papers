module

public import VonKochPrimeError.GapFourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Uniform regularity on the logarithmic scale

The multiplier for a fixed dilation pays for one derivative in
logarithmic time. In particular rounding a time to the nearest
available power below it changes the profile by a controlled amount.
-/

@[expose] public section
open Real Set Filter
open Complex (ZetaZeroIdx zetaZeroVal)
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

theorem phase_lip (γ s t : ℝ) :
    ‖phase γ s - phase γ t‖ ≤ |γ| * |s-t| := by
  have he : phase γ s - phase γ t = (phase γ (s-t) - 1) * phase γ t := by
    rw [sub_mul,one_mul,← phase_add,sub_add_cancel]
  rw [he,norm_mul,phase_norm,mul_one,phase,mul_comm _ Complex.I,← abs_mul,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma factor_times_height (P γ : ℝ) :
    ‖factor P γ‖ * |γ| ≤ exp (P/2) + 1 := by
  have he : |γ| ≤ ‖exponentAt γ‖ := by
    simpa [exponentAt] using Complex.abs_im_le_norm (exponentAt γ)
  refine (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans ?_
  rw [factor,norm_div,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (exponentAt_ne _))]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [Complex.norm_exp,norm_one,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,exponentAt_re]
  ring_nf

def slopeBound (P : ℝ) : ℝ := 2 * Complex.ramanujanTau * (exp (P/2)+1)

lemma slopeBound_pos (P : ℝ) : 0 < slopeBound P := by
  have := Complex.ramanujanTau_pos
  unfold slopeBound
  positivity

theorem profile_lip (rh : RiemannHypothesis) {P : ℝ} (hp : 0 ≤ P) (s t : ℝ) :
    |profile P s - profile P t| ≤ slopeBound P * |s-t| := by
  let F (u : ℝ) (i : ZetaZeroIdx) := gapCoeff P i * phase (ordinate i) u
  have hs (u : ℝ) : Summable (F u) := Summable.of_norm_bounded
    (gapCoeff_summable hp) (fun i => by unfold F; rw [norm_mul,phase_norm,mul_one])
  have hb (i : ZetaZeroIdx) : ‖F s i - F t i‖ ≤
      (2*(exp (P/2)+1)*|s-t|)*(‖zetaZeroVal i‖^2)⁻¹ := by
    unfold F
    rw [← mul_sub,norm_mul,gapCoeff,norm_mul,norm_mul,Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (phase_lip _ _ _) (by positivity)).trans ?_
    rw [← mul_assoc,mul_assoc (2*‖waveCoeff i‖)]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left (waveCoeff_norm i) (by norm_num))
        (factor_times_height P _) (by positivity) (by positivity)) (abs_nonneg _))
    exact le_of_eq (by ring)
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,profile_series hp,
    profile_series hp,add_sub_add_left_eq_sub,← (hs s).tsum_sub (hs t)]
  refine (norm_tsum_le_tsum_norm ((hs s).sub (hs t)).norm).trans
    ((((hs s).sub (hs t)).norm.tsum_le_tsum hb
      (Complex.summable_zetaZeroVal_inv_norm_sq.mul_left _)).trans_eq ?_)
  rw [tsum_mul_left,zero_square_mass rh,slopeBound]
  ring

def heightBound (P : ℝ) : ℝ := 4 * Complex.ramanujanTau * (exp (P/2)-1)

theorem centered_bound (rh : RiemannHypothesis) {P : ℝ} (hp : 0 ≤ P) (t : ℝ) :
    ‖centered P t‖ ≤ heightBound P := by
  have h := profile_bounds rh hp t
  rw [centered,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    heightBound,baseLevel,abs_le]
  constructor <;> linarith

theorem twisted_lip (rh : RiemannHypothesis) {P : ℝ} (hp : 0 ≤ P) (w s t : ℝ) :
    ‖centered P s * phase (-w) s - centered P t * phase (-w) t‖ ≤
      (slopeBound P + heightBound P*|w|) * |s-t| := by
  have he : centered P s * phase (-w) s - centered P t * phase (-w) t =
      (centered P s - centered P t) * phase (-w) s +
        centered P t * (phase (-w) s - phase (-w) t) := by ring
  rw [he,add_mul,mul_assoc (heightBound P)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,phase_norm,mul_one,centered,centered,sub_sub_sub_cancel_right,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact profile_lip rh hp s t
  · rw [norm_mul]
    exact mul_le_mul (centered_bound rh hp t)
      (by simpa only [abs_neg] using phase_lip (-w) s t)
      (norm_nonneg _) ((norm_nonneg _).trans (centered_bound rh hp t))

end
end MathPapers.VonKochPrimeError.Single
