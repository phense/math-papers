-- SPDX-License-Identifier: CC-BY-4.0
module

public import PolynomialLiCriterion.Zeta
import Mathlib.Tactic

/-!
# Square indices

The multiplicity index is the one in the Hadamard product. The density below
counts the parameters k, with no change of variable to the set of squares.
-/

public section
noncomputable section
namespace PolynomialLi
open MathPapers.MertensFareyLi

@[expose] def zetaPoints (i : Complex.ZetaZeroIdx) : ℂ :=
  liZeroTransform (Complex.zetaZeroVal i)

theorem liCoeff_eq : liCoeff = coeff zetaPoints := rfl

theorem zeta_disk_iff : (∀ i, ‖zetaPoints i‖ ≤ 1) ↔ RiemannHypothesis := by
  rw [riemannHypothesis_iff_forall_zetaZeroVal_re_eq_half]
  apply reflected_disk_iff Complex.zetaZeroVal_ne_zero
  intro i
  exact ⟨Complex.zetaZeroOneSub i, by rw [Complex.zetaZeroVal_zetaZeroOneSub,
    Complex.sub_re, Complex.one_re]⟩

theorem zeta_dominant (hNRH : ¬ RiemannHypothesis) :
    ∃ M F, Dominant zetaPoints M F := by
  apply Admissible.exists_dominant zeta_admissible
  by_contra! h
  exact hNRH (zeta_disk_iff.mp h)

/-- An absolute choice of threshold works for every possible dominant multiplicity. -/
theorem square_failure (hNRH : ¬ RiemannHypothesis) :
    ∃ M F, Dominant zetaPoints M F ∧
      BoundedGaps (Bad liCoeff (fun k ↦ k^2) M (1 / 2)) ∧
      0 < lowerDensity (fun k : ℕ ↦ 0 < k ∧ liCoeff (k^2) < -(1 / 2) * M^(k^2)) := by
  obtain ⟨M,F,h⟩ := zeta_dominant hNRH
  have hb := h.bad_gaps zeta_admissible sampling_square h.half_lt
  refine ⟨M,F,h,hb,?_⟩
  exact (hb.mono_eventually (Filter.Eventually.of_forall fun _ hk ↦ ⟨hk.1,hk.2.2⟩)).positive

theorem square_criterion :
    RiemannHypothesis ↔ Test liCoeff (fun k ↦ k^2) :=
  (zeta_admissible.test_iff sampling_square |>.trans zeta_disk_iff).symm

end PolynomialLi
