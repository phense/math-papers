-- SPDX-License-Identifier: CC-BY-4.0
module

public import PolynomialLiCriterion.Intersective
public import PolynomialLiCriterion.Multiset
import Mathlib.Tactic

/-!
# The Li criterion under modular solvability

A zero constant term is sufficient. The following extension also covers
polynomials without rational roots, including the Berend–Bilu sextic.
-/

public section
noncomputable section
namespace PolynomialLi
open Polynomial
universe u

theorem modular_multiset_criterion {ι : Type u} {ρ : ι → ℂ}
    (h0 : ∀ i, ρ i ≠ 0) (hs : Reflected ρ) (hz : ZeroSum ρ)
    (P : ℤ[X]) (hd : 0 < P.natDegree) (hl : 0 < P.leadingCoeff)
    (hm : P.IsEverywhereModSolvable) :
    Test (liSum ρ) (index P) ↔ ∀ i, (ρ i).re = 1 / 2 :=
  multiset_criterion h0 hs hz (sampling_modular hd hl hm)

theorem modular_multiset_failure {ι : Type u} {ρ : ι → ℂ}
    (h0 : ∀ i, ρ i ≠ 0) (hs : Reflected ρ) (hz : ZeroSum ρ)
    (hoff : ¬ ∀ i, (ρ i).re = 1 / 2) :
    ∃ M F, Dominant (points ρ) M F ∧
      ∀ P : ℤ[X], 0 < P.natDegree → 0 < P.leadingCoeff → P.IsEverywhereModSolvable →
        Failure (liSum ρ) (index P) M F.card := by
  obtain ⟨M,F,h,hfail⟩ := multiset_failure h0 hs hz hoff
  exact ⟨M,F,h,fun _ hd hl hm ↦ hfail _ (sampling_modular hd hl hm)⟩

@[expose] def sextic : ℤ[X] := (X ^ 2 - C 13) * (X ^ 2 - C 17) * (X ^ 2 - C 221)

theorem sextic_sampling :
    ¬ sextic.HasRationalRoot ∧ Sampling.{u} (index sextic) := by
  have hi : sextic.IsMinimallyIntersective := isMinimallyIntersective_berendBilu_example
  have hm : sextic.Monic := by unfold sextic; monicity!
  have hl : 0 < sextic.leadingCoeff := by rw [hm.leadingCoeff]; exact zero_lt_one
  exact ⟨hi.2.1,sampling_modular hi.1.one_le_natDegree hl hi.1.isEverywhereModSolvable⟩

end PolynomialLi
