-- SPDX-License-Identifier: CC-BY-4.0
module

public import AbelNicolasErrors.Moments

/-! # The exact correlation and a bound from two conjugate copies -/

@[expose] public section
open Real MeasureTheory Filter Asymptotics
open scoped Topology Interval ComplexConjugate
namespace MathPapers.AbelNicolas
noncomputable section

open SignedAbel
open Complex (ZetaZeroSupport zetaZeroMult)
open VonKochPrimeError.Single (phase phase_norm phase_conj zero_square_mass)
open ProbabilityTheory

def sixthTerm (ρ : ZetaZeroSupport) : ℝ := c ρ ^ 2 / ‖(ρ:ℂ)‖ ^ 2

def sixth : ℝ := ∑' ρ : ZetaZeroSupport, (zetaZeroMult ρ : ℝ)^2 / ‖(ρ:ℂ)‖^6

def correlation (h : ℝ) : ℝ :=
  crossCov h / (√(variance Prod.fst (jointLaw h)) * √(variance Prod.snd (jointLaw h)))

lemma sixthTerm_pos (ρ : ZetaZeroSupport) : 0 < sixthTerm ρ :=
  div_pos (sq_pos_of_pos (c_pos _)) (sq_pos_of_pos (norm_pos_iff.mpr (zero_ne _)))

theorem conjugate_bound (rh : RiemannHypothesis) (ρ : ZetaZeroSupport) :
    (‖(ρ:ℂ)‖ ^ 2)⁻¹ ≤ Complex.ramanujanTau / 2 := by
  classical
  have hn : firstCopy ρ ≠ Complex.zetaZeroConj (firstCopy ρ) := by
    intro he
    have hc := congrArg (fun i ↦ (Complex.zetaZeroVal i).im) he
    simp only [Complex.zetaZeroVal_zetaZeroConj,firstCopy_val,Complex.conj_im] at hc
    exact (abs_pos.mp (by linarith [zero_ordinate rh ρ] : 0 < |(ρ:ℂ).im|)) (by linarith)
  have he := Complex.summable_zetaZeroVal_inv_norm_sq.sum_le_tsum
    {firstCopy ρ,Complex.zetaZeroConj (firstCopy ρ)} (fun _ _ ↦ by positivity)
  rw [zero_square_mass rh,Finset.sum_pair hn,Complex.zetaZeroVal_zetaZeroConj,
    firstCopy_val,Complex.norm_conj] at he
  linarith

lemma sixthTerm_le (rh : RiemannHypothesis) (ρ : ZetaZeroSupport) :
    sixthTerm ρ ≤ c ρ ^ 2 * (Complex.ramanujanTau / 2) := by
  rw [sixthTerm,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (conjugate_bound rh _) (sq_nonneg _)

lemma sixth_sum (rh : RiemannHypothesis) : HasSum sixthTerm sixth := by
  have hs : Summable sixthTerm := Summable.of_nonneg_of_le
    (fun ρ ↦ (sixthTerm_pos ρ).le) (sixthTerm_le rh)
    ((squares rh).summable.mul_right _)
  have he : sixth = ∑' ρ, sixthTerm ρ := by
    rw [sixth]
    refine tsum_congr fun ρ ↦ ?_
    rw [sixthTerm,c]
    ring
  rw [he]
  exact hs.hasSum

theorem sixth_bounds (rh : RiemannHypothesis) :
    0 < sixth ∧ sixth ≤ diagonal * (Complex.ramanujanTau / 2) := by
  obtain ⟨ρ⟩ := zeros_nonempty
  have hs := sixth_sum rh
  exact ⟨(sixthTerm_pos ρ).trans_le ((hs.summable.le_tsum ρ
    (fun σ _ ↦ (sixthTerm_pos σ).le)).trans_eq hs.tsum_eq),
    hasSum_le (sixthTerm_le rh) hs ((squares rh).mul_right _)⟩

lemma a_eq (rh : RiemannHypothesis) (ρ : ZetaZeroSupport) :
    a ρ = (1 - (ρ:ℂ)⁻¹) * (c ρ:ℂ) := by
  rw [← reverse_coeff rh,multiplier_reverse rh,zero_conj rh]
  have h := zero_ne ρ
  field_simp
  ring

lemma a_re (rh : RiemannHypothesis) (ρ : ZetaZeroSupport) :
    (a ρ).re = (1 - 1 / (2 * ‖(ρ:ℂ)‖^2)) * c ρ := by
  simp only [a_eq rh,Complex.mul_re,Complex.sub_re,Complex.one_re,Complex.inv_re,
    Complex.normSq_eq_norm_sq,zero_real rh,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  ring

lemma a_im (rh : RiemannHypothesis) (ρ : ZetaZeroSupport) :
    (a ρ).im = (ρ:ℂ).im / ‖(ρ:ℂ)‖^2 * c ρ := by
  simp only [a_eq rh,Complex.mul_im,Complex.sub_im,Complex.one_im,Complex.inv_im,
    Complex.normSq_eq_norm_sq,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
  ring

theorem covariance_zero (rh : RiemannHypothesis) : crossCov 0 = diagonal - sixth / 2 := by
  refine (cross_series rh 0).unique ?_
  refine ((squares rh).sub ((sixth_sum rh).div_const 2)).congr_fun fun ρ ↦ ?_
  simp only [crossMode,phase,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,
    Complex.mul_re,a_re rh,Complex.ofReal_re,Complex.ofReal_im,sub_zero,sixthTerm]
  ring

theorem correlation_eq (rh : RiemannHypothesis) (h : ℝ) :
    correlation h = crossCov h / diagonal := by
  obtain ⟨hx,hy,hv⟩ := variances rh h
  rw [correlation,hx,hy,Real.mul_self_sqrt hv.le]

theorem correlation_zero (rh : RiemannHypothesis) :
    correlation 0 = 1 - sixth / (2 * diagonal) := by
  rw [correlation_eq rh,covariance_zero rh]
  have hv := diagonal_pos rh
  field_simp

theorem correlation_bounds (rh : RiemannHypothesis) :
    31/32 < correlation 0 ∧ 3953/4000 < correlation 0 ∧ correlation 0 < 1 := by
  have hv := diagonal_pos rh
  obtain ⟨hp,hu⟩ := sixth_bounds rh
  have h : sixth / (2 * diagonal) < 47/4000 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left Complex.ramanujanTau_lt hv]
  have h' : 0 < sixth / (2 * diagonal) := by positivity
  rw [correlation_zero rh]
  exact ⟨by linarith,by linarith,by linarith⟩

end
end MathPapers.AbelNicolas
