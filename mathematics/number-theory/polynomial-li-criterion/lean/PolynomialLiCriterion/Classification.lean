-- SPDX-License-Identifier: CC-BY-4.0
module

public import PolynomialLiCriterion.Polygon
import Mathlib.Tactic

/-!
# Sharpness of the polynomial hypothesis for a universal test

Failure of local solvability yields a finite counterexample inside the open
critical strip. This necessity statement quantifies over multisets. It makes
no inference about the zeros of any individual L-function.
-/

public section
noncomputable section
namespace PolynomialLi
open Polynomial
universe u

/-- All reflected multisets with the Bombieri–Lagarias weight. -/
@[expose] def Universal (P : ℤ[X]) : Prop :=
  ∀ {ι : Type u} (ρ : ι → ℂ), (∀ i, ρ i ≠ 0) → Reflected ρ → ZeroSum ρ →
    (Test (liSum ρ) (index P) ↔ ∀ i, (ρ i).re = 1 / 2)

/-- A smaller class, with both symmetries preserving multiplicities. -/
@[expose] def FiniteTest (P : ℤ[X]) : Prop :=
  ∀ {ι : Type} [Fintype ι] (ρ : ι → ℂ), StripFamily ρ →
    (Test (liSum ρ) (index P) ↔ ∀ i, (ρ i).re = 1 / 2)

theorem finite_obstruction {P : ℤ[X]} {m : ℕ} (hm : 1 < m)
    (hmiss : ∀ x : ℤ, ¬ (m : ℤ) ∣ P.eval x) :
    ∃ ρ : Polygon.Idx m → ℂ, StripFamily ρ ∧ (∀ i, (ρ i).re ≠ 1 / 2) ∧
      ∀ k : ℕ, 0 < index P k → liSum ρ (index P k) = 4 * (m : ℝ) := by
  let : NeZero m := ⟨by omega⟩
  obtain ⟨R,hR,h⟩ := Polygon.radius m
  refine ⟨Polygon.family R,Polygon.strip_family hR h,Polygon.off_line h,?_⟩
  intro k hk
  apply Polygon.liSum_eq_card hR h
  intro hd
  have he : (index P k : ℤ) = P.eval (k : ℤ) :=
    Int.toNat_of_nonneg ((index_pos_iff P k).mp hk).le
  exact hmiss k (he ▸ Int.natCast_dvd_natCast.mpr hd)

theorem finiteTest_iff_modular (P : ℤ[X]) (hd : 0 < P.natDegree) (hl : 0 < P.leadingCoeff) :
    FiniteTest P ↔ P.IsEverywhereModSolvable := by
  constructor
  · intro ht m hm
    by_contra! hmiss
    let : NeZero m := ⟨by omega⟩
    obtain ⟨ρ,hs,hoff,hval⟩ := finite_obstruction hm hmiss
    have hg : Test (liSum ρ) (index P) :=
      Filter.Eventually.of_forall fun k hk ↦ by rw [hval k hk]; positivity
    exact hoff (false,false,0) ((ht ρ hs).mp hg _)
  · intro hm ι _ ρ hs
    exact modular_multiset_criterion hs.nonzero hs.reflected (hasSum_fintype _).summable P hd hl hm

theorem universal_iff_modular (P : ℤ[X]) (hd : 0 < P.natDegree) (hl : 0 < P.leadingCoeff) :
    Universal.{0} P ↔ P.IsEverywhereModSolvable := by
  constructor
  · intro hu
    exact (finiteTest_iff_modular P hd hl).mp fun ρ hs ↦
      hu ρ hs.nonzero hs.reflected (hasSum_fintype _).summable
  · intro hm ι ρ h0 hs hz
    exact modular_multiset_criterion h0 hs hz P hd hl hm

/-- The phase return condition is itself necessary for a universal test. -/
theorem sampling_iff_modular (P : ℤ[X]) (hd : 0 < P.natDegree) (hl : 0 < P.leadingCoeff) :
    Sampling.{0} (index P) ↔ P.IsEverywhereModSolvable := by
  refine ⟨fun ha ↦ (universal_iff_modular P hd hl).mp ?_,sampling_modular hd hl⟩
  exact fun ρ h0 hs hz ↦ multiset_criterion h0 hs hz ha

end PolynomialLi
