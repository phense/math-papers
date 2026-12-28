-- SPDX-License-Identifier: CC-BY-4.0
module

public import AbelNicolasErrors.Correlation
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # What a small shift of the second observation detects -/

@[expose] public section
open Real MeasureTheory Filter Asymptotics
open scoped Topology Interval ComplexConjugate
namespace MathPapers.AbelNicolas
noncomputable section

open SignedAbel
open Complex (ZetaZeroSupport zetaZeroMult)
open VonKochPrimeError.Single (phase phase_norm phase_conj zero_square_mass)
open ProbabilityTheory

lemma frequency_one (ρ : ZetaZeroSupport) : frequency 1 ρ = (ρ:ℂ).im := by
  simp [frequency,speed]

theorem lag_formula (rh : RiemannHypothesis) (h : ℝ) :
    HasSum (fun ρ : ZetaZeroSupport ↦ c ρ ^ 2 *
      ((1 - 1 / (2 * ‖(ρ:ℂ)‖^2)) * cos ((ρ:ℂ).im*h) +
        (ρ:ℂ).im / ‖(ρ:ℂ)‖^2 * sin ((ρ:ℂ).im*h))) (crossCov h) := by
  refine (cross_series rh h).congr_fun fun ρ ↦ ?_
  simp only [crossMode,phase,frequency_one,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    neg_mul,Real.sin_neg,Real.cos_neg,a_re rh,a_im rh]
  ring

lemma auto_series {F : K → ℝ} {p : ZetaZeroSupport → ℂ} (rh : RiemannHypothesis)
    (hf : HasSpectrum (fun z ↦ (F z:ℂ)) p (frequency 1)) (hn : ∀ ρ, ‖p ρ‖ = c ρ) (h : ℝ) :
    HasSum (fun ρ ↦ c ρ ^ 2 * cos ((ρ:ℂ).im*h)) (∫ z, F z * F (orbit h * z) ∂haarK) := by
  refine (spectral_product rh hf (translated_spectrum hf h)).congr_fun fun ρ ↦ ?_
  rw [map_mul,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn,Complex.re_ofReal_mul,
    Complex.conj_re,phase,Complex.exp_ofReal_mul_I_re,frequency_one]

theorem equal_autocovariance (rh : RiemannHypothesis) (h : ℝ) :
    (∫ z, abel z * abel (orbit h * z) ∂haarK) =
      ∫ z, nicolas z * nicolas (orbit h * z) ∂haarK := by
  refine (auto_series rh (abel_spectrum rh) norm_a h).unique
    (auto_series rh (nicolas_spectrum rh) ?_ h)
  intro ρ
  rw [Complex.norm_real,Real.norm_of_nonneg (c_pos _).le]

/-- Group first, then square the exponent-3/2 series. -/
lemma frequency_sum :
    Summable fun ρ : ZetaZeroSupport ↦ |frequency 1 ρ| * c ρ ^ 2 := by
  let d (ρ : ZetaZeroSupport) := (zetaZeroMult ρ : ℝ) * ‖(ρ:ℂ)‖ ^ (-(3/2:ℝ))
  have hd : Summable d := by
    refine (Complex.summable_zetaZeroVal_norm_rpow (by norm_num : (1:ℝ) < 3/2)).sigma.congr
      fun ρ ↦ ?_
    simp only [d,tsum_fintype,Complex.zetaZeroVal_def,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hp (ρ) : 0 ≤ d ρ := by unfold d; positivity
  have hs : Summable (fun ρ ↦ d ρ ^ 2) := by
    refine .of_nonneg_of_le (fun _ ↦ sq_nonneg _) ?_ (hd.mul_right (∑' σ, d σ))
    intro ρ
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hd.le_tsum ρ (fun σ _ ↦ hp σ)) (hp ρ)
  refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun ρ ↦ ?_) hs
  rw [frequency_one]
  refine (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (sq_nonneg _)).trans_eq ?_
  have h := norm_pos_iff.mpr (zero_ne ρ)
  unfold d
  rw [mul_pow,show (‖(ρ:ℂ)‖ ^ (-(3/2:ℝ))) ^ 2 = (‖(ρ:ℂ)‖ ^ 3)⁻¹ by
    rw [sq,← Real.rpow_add h,show -(3/2:ℝ) + -(3/2:ℝ) = -↑(3:ℕ) by norm_num,
      Real.rpow_neg h.le,Real.rpow_natCast] ]
  rw [c]
  field_simp

def modeSlope (ρ : ZetaZeroSupport) (h : ℝ) : ℝ :=
  (a ρ * (c ρ:ℂ) * (phase (-(frequency 1 ρ)) h * ((-(frequency 1 ρ):ℝ):ℂ) * Complex.I)).re

lemma phase_deriv (w h : ℝ) :
    HasDerivAt (phase w) (phase w h * (w:ℂ) * Complex.I) h := by
  refine ((((hasDerivAt_id' h).const_mul w).ofReal_comp.mul_const Complex.I).cexp).congr_deriv ?_
  simp [phase,mul_assoc]

lemma modeSlope_deriv (ρ : ZetaZeroSupport) (h : ℝ) :
    HasDerivAt (crossMode ρ) (modeSlope ρ h) h :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt h
    ((phase_deriv (-(frequency 1 ρ)) h).const_mul (a ρ * (c ρ:ℂ)))

lemma modeSlope_bound (ρ : ZetaZeroSupport) (h : ℝ) :
    ‖modeSlope ρ h‖ ≤ |frequency 1 ρ| * c ρ ^ 2 := by
  rw [modeSlope,Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  simp only [norm_mul,phase_norm,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_neg,
    norm_a,abs_of_pos (c_pos _)]
  ring

theorem cross_deriv (rh : RiemannHypothesis) (h : ℝ) :
    HasDerivAt crossCov (∑' ρ, modeSlope ρ h) h := by
  have he : crossCov = fun t ↦ ∑' ρ, crossMode ρ t :=
    funext fun t ↦ (cross_series rh t).tsum_eq.symm
  rw [he]
  exact hasDerivAt_tsum_of_isPreconnected (g := crossMode) (g' := modeSlope)
    frequency_sum isOpen_univ isPreconnected_univ (fun i t _ ↦ modeSlope_deriv i t)
      (fun i t _ ↦ modeSlope_bound i t) (Set.mem_univ h) (cross_series rh h).summable (Set.mem_univ h)

lemma modeSlope_zero (rh : RiemannHypothesis) (ρ : ZetaZeroSupport) :
    modeSlope ρ 0 = c ρ ^ 2 - sixthTerm ρ / 4 := by
  have he := Complex.sq_norm (ρ:ℂ)
  rw [Complex.normSq_apply,zero_real rh] at he
  have hp := norm_pos_iff.mpr (zero_ne ρ)
  simp only [modeSlope,phase,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_one,add_zero,zero_add,sub_zero,a_im rh,frequency_one,sixthTerm]
  field_simp
  nlinarith [congrArg (fun r : ℝ ↦ r * c ρ ^ 2) he]

theorem lag_derivative (rh : RiemannHypothesis) :
    HasDerivAt crossCov (diagonal - sixth/4) 0 ∧
    diagonal - sixth/4 = (diagonal + crossCov 0)/2 ∧ 0 < diagonal - sixth/4 := by
  have ht := (squares rh).sub ((sixth_sum rh).div_const 4)
  have he : HasSum (fun ρ ↦ modeSlope ρ 0) (diagonal - sixth/4) :=
    ht.congr_fun fun ρ ↦ modeSlope_zero rh ρ
  have hd := cross_deriv rh 0
  rw [he.tsum_eq] at hd
  refine ⟨hd,by rw [covariance_zero rh]; ring,?_⟩
  have hv := diagonal_pos rh
  nlinarith [(sixth_bounds rh).2,mul_lt_mul_of_pos_left Complex.ramanujanTau_lt hv]

theorem lag_direction (rh : RiemannHypothesis) :
    ∀ᶠ h in 𝓝[≠] (0:ℝ), 0 < (correlation h - correlation 0) / h := by
  have hv := diagonal_pos rh
  have hd : HasDerivAt correlation ((diagonal - sixth/4) / diagonal) 0 := by
    rw [show correlation = fun h ↦ crossCov h / diagonal from funext (correlation_eq rh)]
    exact (lag_derivative rh).1.div_const _
  have ht := hd.tendsto_slope.eventually
    (lt_mem_nhds (div_pos (lag_derivative rh).2.2 hv))
  simpa only [slope_def_field,sub_zero] using ht

lemma orbit_zero : orbit 0 = 1 := by
  apply mul_left_cancel (a := orbit 0)
  rw [← orbit_add,add_zero,mul_one]

theorem square_gap (rh : RiemannHypothesis) :
    (∫ z, (abel z - nicolas z)^2 ∂haarK) = sixth := by
  have ha := abel_cont rh
  have hb := nicolas_cont rh
  have h1 := (spectral_square rh (abel_spectrum rh) norm_a).unique (squares rh)
  have h2 := (spectral_square rh (nicolas_spectrum rh)
    (fun ρ ↦ by rw [Complex.norm_real,Real.norm_of_nonneg (c_pos _).le])).unique (squares rh)
  have h3 : (∫ z, abel z * nicolas z ∂haarK) = diagonal - sixth/2 := by
    have hc := covariance_zero rh
    obtain ⟨hx,hy⟩ := means rh 0
    rw [crossCov,covariance,hx,hy] at hc
    simp only [sub_zero,jointLaw] at hc
    rw [law_integral (model_cont rh 0) (g := fun w ↦ w.1 * w.2) (by fun_prop)] at hc
    simpa only [modelPair,Function.comp_apply,orbit_zero,one_mul] using hc
  have he : (fun z ↦ (abel z - nicolas z)^2) =
      fun z ↦ (abel z * abel z + nicolas z * nicolas z) - 2 * (abel z * nicolas z) :=
    funext fun _ ↦ by ring
  have hi : Integrable (fun z ↦ abel z * abel z) haarK := haar_integrable (ha.mul ha)
  have hj : Integrable (fun z ↦ nicolas z * nicolas z) haarK := haar_integrable (hb.mul hb)
  have hs : Integrable (fun z ↦ abel z * abel z + nicolas z * nicolas z) haarK := hi.add hj
  have hp : Integrable (fun z ↦ 2 * (abel z * nicolas z)) haarK :=
    (haar_integrable (ha.mul hb)).const_mul 2
  rw [he,integral_sub hs hp,
    integral_add hi hj,integral_const_mul,h1,h2,h3]
  ring

theorem mean_square_gap (rh : RiemannHypothesis) {s : ℝ} (hs : log 3 ≤ s) :
    Tendsto (averageFrom s (fun u ↦ (X u - Y u)^2)) atTop (𝓝 sixth) := by
  have he := joint_mean rh hs (h := 0) (by simpa using hs)
    (g := fun w ↦ (w.1-w.2)^2) (by fun_prop)
  rw [jointLaw,law_integral (model_cont rh 0) (g := fun w ↦ (w.1-w.2)^2) (by fun_prop)] at he
  simpa only [Function.comp_def,observations,modelPair,orbit_zero,one_mul,add_zero,
    square_gap rh] using he

end
end MathPapers.AbelNicolas
