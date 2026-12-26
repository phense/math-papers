module

public import SignedAbelRemainder.Sector

/-! # Exact detection of shared frequencies by covariance -/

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

def Overlap (j k : ℕ) : Prop :=
  ∃ ρ σ : ZetaZeroSupport, frequency j ρ = frequency k σ

lemma crossTerm_nonneg (rh : RiemannHypothesis) (j k : ℕ) (p : ZetaZeroSupport × ZetaZeroSupport) :
    0 ≤ crossTerm j k p := by
  unfold crossTerm
  split
  · exact ((amplitude_sector rh _).pair_pos (amplitude_sector rh _).conj).le
  · exact le_rfl

theorem overlap_positive (rh : RiemannHypothesis) {j k : ℕ} (h : Overlap j k) :
    0 < ∑' p, crossTerm j k p := by
  obtain ⟨ρ,σ,he⟩ := h
  refine (wave_cross rh j k).summable.tsum_pos (crossTerm_nonneg rh j k) (ρ,σ) ?_
  rw [crossTerm,ite_eq_left he]
  exact (amplitude_sector rh _).pair_pos (amplitude_sector rh _).conj

lemma cross_ne_iff (rh : RiemannHypothesis) (j k : ℕ) :
    (∑' p, crossTerm j k p) ≠ 0 ↔ Overlap j k := by
  refine ⟨fun h ↦ ?_,fun he ↦ (overlap_positive rh he).ne'⟩
  by_contra hn
  have he (p : ZetaZeroSupport × ZetaZeroSupport) : crossTerm j k p = 0 := by
    exact ite_eq_right (fun he ↦ hn ⟨p.1,p.2,he⟩)
  exact h (by simp only [he,tsum_zero])

theorem covariance_criterion (rh : RiemannHypothesis) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    covariance (observable m) (observable n) haarK ≠ 0 ↔
      coeff m ≠ 0 ∧ coeff n ≠ 0 ∧ Overlap (m/2) (n/2) := by
  rw [covariance_formula rh hm hn]
  rw [← cross_ne_iff rh]
  simp only [ne_eq,mul_eq_zero,not_or,and_assoc]

/-- On overlapping spectra the prefactor alone determines the sign. -/
theorem covariance_sign (rh : RiemannHypothesis) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h : Overlap (m/2) (n/2)) :
    ∃ d > 0, covariance (observable m) (observable n) haarK = coeff m * coeff n * d :=
  ⟨_,overlap_positive rh h,covariance_formula rh hm hn⟩

lemma diagonal_pos (rh : RiemannHypothesis) : 0 < diagonal := by
  obtain ⟨ρ⟩ := zeros_nonempty
  rw [← diagonal_sum rh (show 0 < 1 by decide)]
  exact overlap_positive rh ⟨ρ,ρ,rfl⟩

theorem variance_pos_iff (rh : RiemannHypothesis) {n : ℕ} (hn : 2 ≤ n) :
    0 < variance (observable n) haarK ↔ coeff n ≠ 0 := by
  rw [variance_formula rh hn,mul_pos_iff_of_pos_right (diagonal_pos rh),sq_pos_iff]

variable {ι : Type*} [Fintype ι] {n : ι → ℕ}

theorem joint_expectation (rh : RiemannHypothesis) (hn : ∀ i, 2 ≤ n i) (i : ι) :
    (∫ x, x i ∂law (vector n)) = 0 := by
  rw [law_integral (vector_cont rh _) (continuous_apply i)]
  exact centered rh (hn i)

theorem joint_covariance (rh : RiemannHypothesis) (hn : ∀ i, 2 ≤ n i) (i k : ι) :
    covariance (fun x ↦ x i) (fun x ↦ x k) (law (vector n)) =
      coeff (n i) * coeff (n k) * ∑' p, crossTerm (n i/2) (n k/2) p := by
  rw [← covariance_formula rh (hn i) (hn k),covariance,covariance,
    joint_expectation rh hn,joint_expectation rh hn,centered rh (hn i),centered rh (hn k)]
  simp only [sub_zero]
  exact law_integral (vector_cont rh _) ((continuous_apply i).mul (continuous_apply k))

theorem joint_variance (rh : RiemannHypothesis) (hn : ∀ i, 2 ≤ n i) (i : ι) :
    variance (fun x ↦ x i) (law (vector n)) = coeff (n i) ^ 2 * diagonal := by
  rw [← covariance_self (continuous_apply i).measurable.aemeasurable,
    joint_covariance rh hn,diagonal_sum rh (show 0 < n i/2 from by have := hn i; omega),sq]

end
end MathPapers.SignedAbel
