module

public import SignedAbelRemainder.Spectrum

/-! # Grouping all copies of each zero before taking products -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

open VonKochPrimeError.Single
open Complex (ZetaZeroIdx zetaZeroVal)
open scoped ComplexConjugate
open Complex (ZetaZeroSupport zetaZeroMult)

def firstCopy (ρ : ZetaZeroSupport) : ZetaZeroIdx :=
  ⟨ρ,⟨0,Complex.zetaZeroMult_pos ρ⟩⟩

scoped instance zerosCountable : Countable ZetaZeroSupport := by
  refine countable_univ_iff.mp ((countable_range (fun p : PhaseIndex ↦ p.2.1)).mono ?_)
  exact fun ρ _ ↦ ⟨(1,firstCopy ρ),rfl⟩

lemma zeros_nonempty : Nonempty ZetaZeroSupport := by
  obtain ⟨i⟩ := Complex.nonempty_zetaZeroIdx
  exact ⟨i.1⟩

def amplitude (ρ : ZetaZeroSupport) : ℂ := (zetaZeroMult ρ : ℂ) * (1 / (ρ:ℂ)^2)

def frequency (j : ℕ) (ρ : ZetaZeroSupport) : ℝ := (ρ:ℂ).im * speed j

lemma firstCopy_val (ρ : ZetaZeroSupport) : zetaZeroVal (firstCopy ρ) = (ρ:ℂ) :=
  Complex.zetaZeroVal_def _

lemma zero_real (rh : RiemannHypothesis) (ρ : ZetaZeroSupport) :
    (ρ:ℂ).re = 1/2 := by
  rw [← firstCopy_val]
  exact Complex.zetaZeroVal_re_eq_half_of_rh rh _

lemma zero_norm (rh : RiemannHypothesis) (ρ : ZetaZeroSupport) : 4 < ‖(ρ:ℂ)‖ := by
  rw [← firstCopy_val]
  exact zero_large rh _

lemma zero_ordinate (rh : RiemannHypothesis) (ρ : ZetaZeroSupport) :
    7/2 < |(ρ:ℂ).im| := by
  have hn := zero_norm rh ρ
  have he := Complex.sq_norm (ρ:ℂ)
  rw [Complex.normSq_apply,zero_real rh] at he
  nlinarith [sq_abs (ρ:ℂ).im,abs_nonneg (ρ:ℂ).im]

lemma frequency_ne (rh : RiemannHypothesis) {j : ℕ} (hj : 0 < j) (ρ : ZetaZeroSupport) :
    frequency j ρ ≠ 0 :=
  mul_ne_zero (abs_pos.mp (by linarith [zero_ordinate rh ρ])) (speed_pos hj).ne'

lemma frequency_inj (rh : RiemannHypothesis) {j : ℕ} (hj : 0 < j) :
    Function.Injective (frequency j) := by
  intro ρ σ he
  exact Subtype.ext (Complex.ext ((zero_real rh ρ).trans (zero_real rh σ).symm)
    (mul_right_cancel₀ (speed_pos hj).ne' he))

lemma copies_equal (j : ℕ) (ρ : ZetaZeroSupport) (i : Fin (zetaZeroMult ρ)) :
    coord (j,⟨ρ,i⟩) = coord (j,firstCopy ρ) := by
  apply orbit_dense.equalizer (coord_cont _) (coord_cont _)
  funext t
  simp only [Function.comp_apply,coord_scaled,ordinate,Complex.zetaZeroVal_def]
  rfl

lemma amplitude_summable (rh : RiemannHypothesis) :
    Summable fun ρ ↦ ‖amplitude ρ‖ := by
  have hs := (amp_summable rh 0).of_norm.sigma
  refine (hs.congr fun ρ ↦ ?_).norm
  simp [amp,amplitude,Complex.zetaZeroVal_def,tsum_fintype]

lemma grouped_wave (rh : RiemannHypothesis) (j : ℕ) (z : K) :
    HasSum (fun ρ ↦ amplitude ρ * coord (j,firstCopy ρ) z) (wave j z:ℂ) := by
  have ha : Summable (fun ρ ↦ amplitude ρ * coord (j,firstCopy ρ) z) :=
    .of_norm_bounded (amplitude_summable rh) fun _ ↦ by rw [norm_mul,coord_norm,mul_one]
  have hs : Summable (fun i ↦ amp 0 i * coord (j,i) z) :=
    .of_norm_bounded (amp_summable rh 0) fun i ↦ by rw [norm_mul,coord_norm,mul_one]
  suffices (wave j z:ℂ) = ∑' ρ, amplitude ρ * coord (j,firstCopy ρ) z by
    rw [this]
    exact ha.hasSum
  rw [wave_series rh,hs.tsum_sigma]
  refine tsum_congr fun ρ ↦ ?_
  simp only [copies_equal,amp,Complex.zetaZeroVal_def,tsum_fintype,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,amplitude]
  ring

/-- Every distinct zero contributes its analytic multiplicity times 1/ρ². -/
theorem wave_spectrum (rh : RiemannHypothesis) (j : ℕ) :
    HasSpectrum (fun z ↦ (wave j z:ℂ)) amplitude (frequency j) := by
  refine ⟨amplitude_summable rh,fun ρ ↦ coord (j,firstCopy ρ),fun _ ↦ coord_cont _,
    fun ρ ↦ ?_,fun z ↦ (grouped_wave rh j z).tsum_eq.symm⟩
  intro t
  dsimp only
  rw [coord_orbit,freq,frequency,ordinate,firstCopy_val]
end
end MathPapers.SignedAbel
