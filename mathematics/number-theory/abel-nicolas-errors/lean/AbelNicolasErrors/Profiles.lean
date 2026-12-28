-- SPDX-License-Identifier: CC-BY-4.0
module

public import AbelNicolasErrors.Arithmetic
public import AbelNicolasErrors.Kernel

/-! # Recovery on the complete profiles, including all their translates -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval ComplexConjugate
namespace MathPapers.AbelNicolas
noncomputable section

open SignedAbel
open Complex (ZetaZeroSupport zetaZeroMult)

def character (ρ : ZetaZeroSupport) := coord (1,firstCopy ρ)

def a (ρ : ZetaZeroSupport) : ℂ := -amplitude ρ

def c (ρ : ZetaZeroSupport) : ℝ := (zetaZeroMult ρ : ℝ) / ‖(ρ:ℂ)‖^2

def nicolas : K → ℝ := shifted 1 abel

lemma character_cont (ρ : ZetaZeroSupport) : Continuous (character ρ) := coord_cont _

lemma character_freq (ρ : ZetaZeroSupport) :
    HasFrequency (character ρ) (frequency 1 ρ) := by
  intro u
  rw [character,coord_orbit,freq,frequency,VonKochPrimeError.Single.ordinate,firstCopy_val]

lemma zero_ne (ρ : ZetaZeroSupport) : (ρ:ℂ) ≠ 0 := by
  rw [← firstCopy_val]
  exact Complex.zetaZeroVal_ne_zero _

lemma c_pos (ρ : ZetaZeroSupport) : 0 < c ρ := by
  have hm := Complex.zetaZeroMult_pos ρ
  have hp := norm_pos_iff.mpr (zero_ne ρ)
  unfold c
  positivity

lemma norm_a (ρ : ZetaZeroSupport) : ‖a ρ‖ = c ρ := by
  rw [a,norm_neg,amplitude,norm_mul,Complex.norm_natCast,norm_div,norm_one,norm_pow,c]
  ring

lemma c_summable (rh : RiemannHypothesis) : Summable c := by
  refine (amplitude_summable rh).congr fun ρ ↦ ?_
  rw [← norm_a,a,norm_neg]

lemma abel_sum (rh : RiemannHypothesis) (z : K) :
    HasSum (fun ρ ↦ a ρ * character ρ z) (abel z : ℂ) := by
  simpa only [a,character,abel,Complex.ofReal_neg,neg_mul] using (grouped_wave rh 1 z).neg

lemma zero_conj (rh : RiemannHypothesis) (ρ : ZetaZeroSupport) :
    conj (ρ:ℂ) = 1 - (ρ:ℂ) := by
  apply Complex.ext <;> simp [zero_real rh]
  ring

theorem multiplier_forward (rh : RiemannHypothesis) (ρ : ZetaZeroSupport) :
    multiplier 1 (frequency 1 ρ) = -(ρ:ℂ) / (1 - (ρ:ℂ)) := by
  have hc : (1:ℂ)/2 - (frequency 1 ρ:ℂ) * (1:ℝ) * Complex.I = conj (ρ:ℂ) := by
    apply Complex.ext <;> simp [frequency,speed,zero_real rh]
  have hn : conj (ρ:ℂ) ≠ 0 := by simpa using zero_ne ρ
  rw [multiplier,hc,← zero_conj rh]
  field_simp
  rw [zero_conj rh]
  ring

theorem multiplier_reverse (rh : RiemannHypothesis) (ρ : ZetaZeroSupport) :
    multiplier (-1) (frequency 1 ρ) = -conj (ρ:ℂ) / (ρ:ℂ) := by
  have hc : (1:ℂ)/2 - (frequency 1 ρ:ℂ) * ((-1:ℝ):ℂ) * Complex.I = (ρ:ℂ) := by
    apply Complex.ext <;> simp [frequency,speed,zero_real rh]
  rw [multiplier,hc,zero_conj rh]
  have hn := zero_ne ρ
  field_simp
  ring

theorem multiplier_unit (rh : RiemannHypothesis) (ρ : ZetaZeroSupport) :
    ‖multiplier 1 (frequency 1 ρ)‖ = 1 := by
  rw [multiplier_forward rh,← zero_conj rh,norm_div,norm_neg,Complex.norm_conj,
    div_self (norm_ne_zero_iff.mpr (zero_ne ρ))]

lemma c_complex (ρ : ZetaZeroSupport) :
    (c ρ:ℂ) = (zetaZeroMult ρ:ℂ) / ((ρ:ℂ) * conj (ρ:ℂ)) := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,c,Complex.ofReal_div,Complex.ofReal_natCast]

theorem forward_coeff (rh : RiemannHypothesis) (ρ : ZetaZeroSupport) :
    multiplier 1 (frequency 1 ρ) * a ρ = (c ρ:ℂ) := by
  rw [multiplier_forward rh,← zero_conj rh,c_complex,a,amplitude]
  have hn := zero_ne ρ
  have hc : conj (ρ:ℂ) ≠ 0 := by simpa using hn
  field_simp

theorem reverse_coeff (rh : RiemannHypothesis) (ρ : ZetaZeroSupport) :
    multiplier (-1) (frequency 1 ρ) * (c ρ:ℂ) = a ρ := by
  rw [multiplier_reverse rh,c_complex,a,amplitude]
  have hn := zero_ne ρ
  have hc : conj (ρ:ℂ) ≠ 0 := by simpa using hn
  field_simp

theorem nicolas_sum (rh : RiemannHypothesis) (z : K) :
    HasSum (fun ρ ↦ (c ρ:ℂ) * character ρ z) (nicolas z : ℂ) := by
  have hs : Summable (fun ρ ↦ ‖a ρ‖) := by simpa only [norm_a] using c_summable rh
  simpa only [forward_coeff rh,nicolas] using
    shifted_sum hs character_cont character_freq (abel_sum rh) 1 z

lemma nicolas_cont (rh : RiemannHypothesis) : Continuous nicolas := by
  have h : Continuous (fun z ↦ ∑' ρ, (c ρ:ℂ) * character ρ z) :=
    continuous_tsum (fun _ ↦ continuous_const.mul (character_cont _)) (c_summable rh)
      (fun ρ z ↦ by
        rw [norm_mul,character,coord_norm,mul_one,Complex.norm_real,
          Real.norm_of_nonneg (c_pos _).le])
  simp_rw [fun z ↦ (nicolas_sum rh z).tsum_eq] at h
  exact Complex.continuous_re.comp h

lemma inverse_shift (rh : RiemannHypothesis) (z : K) :
    shifted (-1) nicolas z = abel z := by
  have hs : Summable (fun ρ ↦ ‖(c ρ:ℂ)‖) := by
    simpa only [Complex.norm_real,Real.norm_of_nonneg (c_pos _).le] using c_summable rh
  have h := shifted_sum hs character_cont character_freq (nicolas_sum rh) (-1) z
  simp_rw [reverse_coeff rh] at h
  exact Complex.ofReal_injective (h.unique (abel_sum rh z))

theorem profile_recovery (rh : RiemannHypothesis) (u : ℝ) :
    nicolas (orbit u) = recovery 1 (abel ∘ orbit) u ∧
    abel (orbit u) = recovery (-1) (nicolas ∘ orbit) u :=
  ⟨shifted_orbit 1 abel u,(inverse_shift rh _).symm.trans (shifted_orbit _ _ _)⟩

theorem abel_spectrum (rh : RiemannHypothesis) :
    HasSpectrum (fun z ↦ (abel z:ℂ)) a (frequency 1) :=
  ⟨by simpa only [norm_a] using c_summable rh,character,character_cont,
    character_freq,fun z ↦ (abel_sum rh z).tsum_eq.symm⟩

theorem nicolas_spectrum (rh : RiemannHypothesis) :
    HasSpectrum (fun z ↦ (nicolas z:ℂ)) (fun ρ ↦ (c ρ:ℂ)) (frequency 1) :=
  ⟨by simpa only [Complex.norm_real,Real.norm_of_nonneg (c_pos _).le] using c_summable rh,
    character,character_cont,character_freq,fun z ↦ (nicolas_sum rh z).tsum_eq.symm⟩

end
end MathPapers.AbelNicolas
