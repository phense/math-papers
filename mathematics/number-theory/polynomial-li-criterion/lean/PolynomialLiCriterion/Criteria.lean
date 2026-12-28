-- SPDX-License-Identifier: CC-BY-4.0
module

public import PolynomialLiCriterion.Square
public import PolynomialLiCriterion.Modular

/-!
# Li's criterion on integer polynomial samples

One radius and one finite set, both independent of the sampling polynomial,
describe all the failed tests. The polynomial may be nonpositive at small k.
-/

public section
noncomputable section
namespace PolynomialLi
open MathPapers.MertensFareyLi Filter Polynomial

theorem sampling_criterion {a : ℕ → ℕ} (ha : Sampling.{0} a) :
    RiemannHypothesis ↔ Test liCoeff a :=
  (zeta_admissible.test_iff ha |>.trans zeta_disk_iff).symm

theorem polynomial_li_criterion (P : ℤ[X]) (hd : 0 < P.natDegree)
    (hl : 0 < P.leadingCoeff) (h0 : P.eval 0 = 0) :
    RiemannHypothesis ↔ ∀ᶠ k : ℕ in atTop, 0 < P.eval (k : ℤ) → 0 ≤ liCoeff (index P k) := by
  simpa only [Test, index_pos_iff] using sampling_criterion (sampling_polynomial hd hl h0)

theorem polynomial_pos_of_rh (hRH : RiemannHypothesis) (P : ℤ[X]) (k : ℕ)
    (hk : 0 < P.eval (k : ℤ)) : 0 < liCoeff (index P k) :=
  liCoeff_pos_of_rh hRH ((index_pos_iff P k).mpr hk)

theorem sampling_failure (hNRH : ¬ RiemannHypothesis) :
    ∃ M F, Dominant zetaPoints M F ∧
      ∀ a : ℕ → ℕ, Sampling.{0} a → Failure liCoeff a M F.card := by
  obtain ⟨M,F,h⟩ := zeta_dominant hNRH
  exact ⟨M,F,h,fun _ ha ↦ h.failure zeta_admissible ha⟩

theorem polynomial_failure (hNRH : ¬ RiemannHypothesis) :
    ∃ M F, Dominant zetaPoints M F ∧
      ∀ P : ℤ[X], 0 < P.natDegree → 0 < P.leadingCoeff → P.eval 0 = 0 →
        Failure liCoeff (index P) M F.card := by
  obtain ⟨M,F,h,hfail⟩ := sampling_failure hNRH
  exact ⟨M,F,h,fun _ hd hl h0 ↦ hfail _ (sampling_polynomial hd hl h0)⟩

/-- The density, the normalized limsup, and the one-sided root test with the
index and sign written out. Any full maximal fiber gives the same answer. -/
theorem polynomial_limits {M : ℝ} {F : Finset Complex.ZetaZeroIdx}
    (h : Dominant zetaPoints M F) (P : ℤ[X]) (hd : 0 < P.natDegree)
    (hl : 0 < P.leadingCoeff) (h0 : P.eval 0 = 0) :
    (∀ c : ℝ, c < F.card → 0 < lowerDensity (fun k : ℕ ↦
      0 < k ∧ 0 < P.eval (k : ℤ) ∧ liCoeff (index P k) < -c * M^(index P k))) ∧
    limsup (fun k ↦ -liCoeff (index P k) / M^(index P k)) atTop = (F.card : ℝ) ∧
    limsup (fun k ↦ (max 1 (-liCoeff (index P k))) ^ ((index P k : ℝ)⁻¹)) atTop = M := by
  have hf := h.failure zeta_admissible (sampling_polynomial hd hl h0)
  refine ⟨?_,hf.amplitude,hf.rate⟩
  intro c hc
  have he : Bad liCoeff (index P) M c = fun k : ℕ ↦
      0 < k ∧ 0 < P.eval (k : ℤ) ∧ liCoeff (index P k) < -c * M^(index P k) := by
    funext k
    simp only [Bad, index_pos_iff]
  rw [← he]
  exact hf.density c hc

theorem modular_criterion (P : ℤ[X]) (hd : 0 < P.natDegree) (hl : 0 < P.leadingCoeff)
    (hm : P.IsEverywhereModSolvable) :
    RiemannHypothesis ↔ Test liCoeff (index P) :=
  sampling_criterion (sampling_modular hd hl hm)

theorem modular_failure (hNRH : ¬ RiemannHypothesis) :
    ∃ M F, Dominant zetaPoints M F ∧
      ∀ P : ℤ[X], 0 < P.natDegree → 0 < P.leadingCoeff → P.IsEverywhereModSolvable →
        Failure liCoeff (index P) M F.card := by
  obtain ⟨M,F,h,hfail⟩ := sampling_failure hNRH
  exact ⟨M,F,h,fun _ hd hl hm ↦ hfail _ (sampling_modular hd hl hm)⟩

theorem sextic_example :
    ¬ sextic.HasRationalRoot ∧ (RiemannHypothesis ↔ Test liCoeff (index sextic)) :=
  ⟨sextic_sampling.{0}.1,sampling_criterion sextic_sampling.2⟩

end PolynomialLi
