module

public import SignedAbelRemainder.Covariance

/-! # The least absolute frequency distinguishes the largest active denominator -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

open VonKochPrimeError.Single
open Complex (ZetaZeroIdx zetaZeroVal)
open scoped ComplexConjugate
open Complex (ZetaZeroSupport zetaZeroMult)
open ProbabilityTheory

lemma least_ordinate (rh : RiemannHypothesis) :
    ∃ ρ : ZetaZeroSupport, ∀ σ : ZetaZeroSupport, |(ρ:ℂ).im| ≤ |(σ:ℂ).im| := by
  classical
  obtain ⟨i⟩ := Complex.nonempty_zetaZeroIdx
  let s := (Complex.finite_zetaZeroIdx_norm_le ‖zetaZeroVal i‖).toFinset
  have hm (j : ZetaZeroIdx) : j ∈ s ↔ ‖zetaZeroVal j‖ ≤ ‖zetaZeroVal i‖ :=
    Set.Finite.mem_toFinset _
  obtain ⟨j,hj,hmin⟩ := s.exists_min_image (fun k ↦ ‖zetaZeroVal k‖)
    ⟨i,(hm i).mpr le_rfl⟩
  have h (k : ZetaZeroIdx) : ‖zetaZeroVal j‖ ≤ ‖zetaZeroVal k‖ := by
    rcases le_total ‖zetaZeroVal k‖ ‖zetaZeroVal i‖ with hv | hv
    · exact hmin k ((hm k).mpr hv)
    · exact ((hm j).mp hj).trans hv
  refine ⟨j.1,fun σ ↦ ?_⟩
  have he := pow_le_pow_left₀ (norm_nonneg _) (h (firstCopy σ)) 2
  rw [Complex.zetaZeroVal_def j,firstCopy_val,Complex.sq_norm,Complex.sq_norm,
    Complex.normSq_apply,Complex.normSq_apply,zero_real rh,zero_real rh] at he
  nlinarith [sq_abs (j.1:ℂ).im,sq_abs (σ:ℂ).im,abs_nonneg (σ:ℂ).im,abs_nonneg (j.1:ℂ).im]

lemma least_separates (rh : RiemannHypothesis) {ρ : ZetaZeroSupport}
    (hρ : ∀ σ : ZetaZeroSupport, |(ρ:ℂ).im| ≤ |(σ:ℂ).im|)
    {k j : ℕ} (hk : 0 < k) (hkj : k < j) (σ : ZetaZeroSupport) :
    frequency k σ ≠ frequency j ρ := by
  have hj : 0 < j := by omega
  have hlt : |frequency j ρ| < |frequency k σ| := by
    rw [frequency,frequency,abs_mul,abs_mul,abs_of_pos (speed_pos hk),abs_of_pos (speed_pos hj)]
    exact (mul_lt_mul_of_pos_left (speed_anti hk hkj)
      (by linarith [zero_ordinate rh ρ] : 0 < |(ρ:ℂ).im|)).trans_le
        (mul_le_mul_of_nonneg_right (hρ σ) (speed_pos hk).le)
  exact fun he ↦ hlt.ne (congrArg abs he.symm)

theorem projection_series (rh : RiemannHypothesis) (k j : ℕ) (ρ : ZetaZeroSupport) :
    HasSum (fun σ ↦ if frequency k σ = frequency j ρ then amplitude σ else 0)
      (∫ z, (wave k z:ℂ) * conj (coord (j,firstCopy ρ) z) ∂haarK) := by
  have hc : HasSpectrum (coord (j,firstCopy ρ)) (fun _ : Unit ↦ 1) (fun _ ↦ frequency j ρ) := by
    refine ⟨(hasSum_fintype _).summable,fun _ ↦ coord (j,firstCopy ρ),fun _ ↦ coord_cont _,
      fun _ t ↦ ?_,fun z ↦ ?_⟩
    · simp only [coord_orbit,freq,ordinate,firstCopy_val,frequency]
    · simp [tsum_fintype]
  have h := (Equiv.prodUnique ZetaZeroSupport Unit).symm.hasSum_iff.mpr
    ((wave_spectrum rh k).mul hc.conj).integral
  refine h.congr_fun fun σ ↦ ?_
  change _ = if frequency k σ + -frequency j ρ = 0 then amplitude σ * conj 1 else 0
  simp only [← sub_eq_add_neg,sub_eq_zero,map_one,mul_one]

lemma projection_diagonal (rh : RiemannHypothesis) {j : ℕ} (hj : 0 < j)
    (ρ : ZetaZeroSupport) :
    (∫ z, (wave j z:ℂ) * conj (coord (j,firstCopy ρ) z) ∂haarK) = amplitude ρ := by
  rw [← (projection_series rh j j ρ).tsum_eq,tsum_eq_single ρ]
  · simp
  · intro σ h
    exact ite_eq_right (fun he ↦ h (frequency_inj rh hj he))

lemma projection_lower (rh : RiemannHypothesis) {ρ : ZetaZeroSupport}
    (hρ : ∀ σ : ZetaZeroSupport, |(ρ:ℂ).im| ≤ |(σ:ℂ).im|)
    {k j : ℕ} (hk : 0 < k) (hkj : k < j) :
    (∫ z, (wave k z:ℂ) * conj (coord (j,firstCopy ρ) z) ∂haarK) = 0 := by
  rw [← (projection_series rh k j ρ).tsum_eq]
  simp only [ite_eq_right (least_separates rh hρ hk hkj _),tsum_zero]

end
end MathPapers.SignedAbel
