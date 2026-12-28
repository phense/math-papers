-- SPDX-License-Identifier: CC-BY-4.0
module

public import AbelNicolasErrors.Distribution

/-! # The diagonal of the joint law, with distinct signed zeros -/

@[expose] public section
open Real MeasureTheory Filter Asymptotics
open scoped Topology Interval ComplexConjugate
namespace MathPapers.AbelNicolas
noncomputable section

open SignedAbel
open Complex (ZetaZeroSupport zetaZeroMult)
open VonKochPrimeError.Single (phase phase_norm phase_conj zero_square_mass)
open ProbabilityTheory

variable {F G : K → ℝ} {p q : ZetaZeroSupport → ℂ}

lemma translated_spectrum (hf : HasSpectrum (fun z ↦ (F z:ℂ)) p (frequency 1)) (h : ℝ) :
    HasSpectrum (fun z ↦ (F (orbit h * z):ℂ))
      (fun ρ ↦ p ρ * phase (frequency 1 ρ) h) (frequency 1) := by
  obtain ⟨hp,χ,hc,hw,he⟩ := hf
  refine ⟨by simpa only [norm_mul,phase_norm,mul_one] using hp,χ,hc,hw,fun z ↦ ?_⟩
  rw [he]
  refine tsum_congr fun ρ ↦ ?_
  rw [congrFun ((hw ρ).translate (hc ρ) h) z,mul_assoc]

lemma spectral_mean (rh : RiemannHypothesis)
    (hf : HasSpectrum (fun z ↦ (F z:ℂ)) p (frequency 1)) :
    (∫ z, F z ∂haarK) = 0 := by
  simpa only [ite_eq_right (frequency_ne rh (show 0 < 1 by decide) _),tsum_zero,
    integral_complex_ofReal,eq_comm (a := (0:ℂ)),Complex.ofReal_eq_zero]
    using hf.integral.tsum_eq

lemma spectral_product (rh : RiemannHypothesis)
    (hf : HasSpectrum (fun z ↦ (F z:ℂ)) p (frequency 1))
    (hg : HasSpectrum (fun z ↦ (G z:ℂ)) q (frequency 1)) :
    HasSum (fun ρ ↦ (p ρ * conj (q ρ)).re) (∫ z, F z * G z ∂haarK) := by
  classical
  have he := (hf.mul hg.conj).integral
  simp only [Complex.conj_ofReal,← Complex.ofReal_mul,integral_complex_ofReal] at he
  have hr := Complex.hasSum_re he
  rw [Complex.ofReal_re] at hr
  refine hr.prod_fiberwise fun ρ ↦ ?_
  refine (hasSum_ite_eq ρ ((p ρ * conj (q ρ)).re)).congr_fun fun σ ↦ ?_
  by_cases e : σ = ρ
  · subst σ
    simp
  · have hn : frequency 1 ρ ≠ frequency 1 σ :=
      fun h ↦ e (frequency_inj rh (show 0 < 1 by decide) h).symm
    simp [← sub_eq_add_neg,sub_eq_zero,hn,e]

lemma spectral_square (rh : RiemannHypothesis)
    (hf : HasSpectrum (fun z ↦ (F z:ℂ)) p (frequency 1))
    (hn : ∀ ρ, ‖p ρ‖ = c ρ) :
    HasSum (fun ρ ↦ c ρ ^ 2) (∫ z, F z * F z ∂haarK) := by
  refine (spectral_product rh hf hf).congr_fun fun ρ ↦ ?_
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,hn]

lemma diagonal_eq : diagonal = ∑' ρ, c ρ ^ 2 := by
  rw [diagonal]
  refine tsum_congr fun ρ ↦ ?_
  rw [c,div_pow,← pow_mul]

lemma squares (rh : RiemannHypothesis) : HasSum (fun ρ ↦ c ρ ^ 2) diagonal := by
  rw [diagonal_eq]
  exact (spectral_square rh (abel_spectrum rh) norm_a).summable.hasSum

theorem means (rh : RiemannHypothesis) (h : ℝ) :
    (∫ y, y.1 ∂jointLaw h) = 0 ∧ (∫ y, y.2 ∂jointLaw h) = 0 := by
  rw [jointLaw,law_integral (model_cont rh h) continuous_fst,
    law_integral (model_cont rh h) continuous_snd]
  exact ⟨spectral_mean rh (abel_spectrum rh),
    spectral_mean rh (translated_spectrum (nicolas_spectrum rh) h)⟩

theorem variances (rh : RiemannHypothesis) (h : ℝ) :
    variance Prod.fst (jointLaw h) = diagonal ∧
    variance Prod.snd (jointLaw h) = diagonal ∧ 0 < diagonal := by
  obtain ⟨hx,hy⟩ := means rh h
  refine ⟨?_,?_,diagonal_pos rh⟩
  · rw [← covariance_self continuous_fst.measurable.aemeasurable,covariance,hx]
    simp only [sub_zero,jointLaw]
    rw [law_integral (model_cont rh h) (g := fun w ↦ w.1 * w.1) (by fun_prop)]
    exact (spectral_square rh (abel_spectrum rh) norm_a).unique (squares rh)
  · rw [← covariance_self continuous_snd.measurable.aemeasurable,covariance,hy]
    simp only [sub_zero,jointLaw]
    rw [law_integral (model_cont rh h) (g := fun w ↦ w.2 * w.2) (by fun_prop)]
    refine (spectral_square rh (translated_spectrum (nicolas_spectrum rh) h) ?_).unique (squares rh)
    intro ρ
    rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (c_pos _).le]

def crossCov (h : ℝ) : ℝ := covariance Prod.fst Prod.snd (jointLaw h)

def crossMode (ρ : ZetaZeroSupport) (h : ℝ) : ℝ :=
  (a ρ * (c ρ:ℂ) * phase (-(frequency 1 ρ)) h).re

theorem cross_series (rh : RiemannHypothesis) (h : ℝ) :
    HasSum (fun ρ ↦ crossMode ρ h) (crossCov h) := by
  obtain ⟨hx,hy⟩ := means rh h
  rw [crossCov,covariance,hx,hy]
  simp only [sub_zero,jointLaw]
  rw [law_integral (model_cont rh h) (g := fun w ↦ w.1 * w.2) (by fun_prop)]
  refine (spectral_product rh (abel_spectrum rh)
    (translated_spectrum (nicolas_spectrum rh) h)).congr_fun fun ρ ↦ ?_
  simp only [map_mul,Complex.conj_ofReal,phase_conj,crossMode,mul_assoc]

end
end MathPapers.AbelNicolas
