module

public import SignedAbelRemainder.Projection

/-! # Positive definiteness on distinct active coordinates, even with resonances -/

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

variable {ι : Type*} [Fintype ι] {n : ι → ℕ} {a : ι → ℝ}

lemma active_even {m : ℕ} (hm : coeff m ≠ 0) : 2 ∣ m := by
  by_contra h
  exact hm (by rw [coeff,ite_eq_right h])

lemma maximal_active (hi : Function.Injective n) (hc : ∀ i, coeff (n i) ≠ 0) (ha : a ≠ 0) :
    ∃ i, a i ≠ 0 ∧ ∀ k, k ≠ i → a k ≠ 0 → n k / 2 < n i / 2 := by
  classical
  have he : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  obtain ⟨i0,hi0⟩ := he
  let s := Finset.univ.filter fun i ↦ a i ≠ 0
  have hs (i : ι) : i ∈ s ↔ a i ≠ 0 := by simp [s]
  obtain ⟨i,hi',hmax⟩ := s.exists_max_image n ⟨i0,(hs i0).mpr hi0⟩
  refine ⟨i,(hs i).mp hi',fun k hki hak ↦ ?_⟩
  have hlt := lt_of_le_of_ne (hmax k ((hs k).mpr hak)) (hi.ne hki)
  have := active_even (hc i)
  omega

lemma sum_projection (rh : RiemannHypothesis) (n : ι → ℕ) (a : ι → ℝ)
    (j : ℕ) (ρ : ZetaZeroSupport) :
    (∫ z, ((∑ i, a i * observable (n i) z : ℝ):ℂ) * conj (coord (j,firstCopy ρ) z) ∂haarK)
      = ∑ i, ((a i * coeff (n i) : ℝ):ℂ) *
        ∫ z, (wave (n i/2) z:ℂ) * conj (coord (j,firstCopy ρ) z) ∂haarK := by
  simp only [Complex.ofReal_sum,Finset.sum_mul]
  rw [integral_finsetSum (f := fun i z ↦ ((a i * observable (n i) z : ℝ):ℂ) *
      conj (coord (j,firstCopy ρ) z)) _ (fun i _ ↦ haar_integrable
    ((Complex.continuous_ofReal.comp ((continuous_const (y := a i)).mul (observable_cont rh (n i)))).mul
      (coord_cont (j,firstCopy ρ)).star))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [observable,Complex.ofReal_mul]
  ring

theorem no_linear_relation (rh : RiemannHypothesis) (hn : ∀ i, 2 ≤ n i)
    (hi : Function.Injective n) (hc : ∀ i, coeff (n i) ≠ 0) (ha : a ≠ 0) :
    ∃ z, ∑ i, a i * observable (n i) z ≠ 0 := by
  classical
  by_contra! hz
  obtain ⟨i,hai,hmax⟩ := maximal_active hi hc ha
  obtain ⟨ρ,hρ⟩ := least_ordinate rh
  have h := sum_projection rh n a (n i/2) ρ
  have hp (k : ι) : 0 < n k/2 := by have := hn k; omega
  rw [Finset.sum_eq_single i,projection_diagonal rh (hp i)] at h
  · simp only [hz,Complex.ofReal_zero,zero_mul,integral_zero] at h
    have hne : amplitude ρ ≠ 0 := by
      intro he
      have hh := (amplitude_sector rh ρ).re_neg
      simp [he] at hh
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hai (hc i))) hne) h.symm
  · intro k _ hki
    by_cases hk : a k = 0
    · simp [hk]
    rw [projection_lower rh hρ (hp k) (hmax k hki hk),mul_zero]
  · simp

/-- The covariance matrix is positive definite in its quadratic-form characterization. -/
theorem positive_definite (rh : RiemannHypothesis) (hn : ∀ i, 2 ≤ n i)
    (hi : Function.Injective n) (hc : ∀ i, coeff (n i) ≠ 0) (ha : a ≠ 0) :
    0 < variance (fun x : ι → ℝ ↦ ∑ i, a i * x i) (law (vector n)) := by
  let g (x : ι → ℝ) := ∑ i, a i * x i
  have hg : Continuous g := by unfold g; fun_prop
  have he : (∫ x, g x ∂law (vector n)) = 0 := by
    rw [law_integral (vector_cont rh _) hg]
    unfold g vector
    rw [integral_finsetSum _ (fun i _ ↦
      (haar_integrable (observable_cont rh (n i))).const_mul (a i))]
    simp only [integral_const_mul,fun i ↦ centered rh (hn i),mul_zero,Finset.sum_const_zero]
  change 0 < variance g _
  rw [variance_eq_integral hg.measurable.aemeasurable,he]
  simp only [sub_zero]
  rw [law_integral (g := fun x ↦ g x ^ 2) (vector_cont rh _) (hg.pow 2)]
  obtain ⟨z,hz⟩ := no_linear_relation rh hn hi hc ha
  have hcont : Continuous fun z ↦ (g (vector n z))^2 := (hg.comp (vector_cont rh _)).pow 2
  exact integral_pos_of_integrable_nonneg_ne_zero (x := z) hcont (haar_integrable hcont)
    (fun _ ↦ sq_nonneg _) (pow_ne_zero _ hz)

end
end MathPapers.SignedAbel
