-- SPDX-License-Identifier: CC-BY-4.0
module

public import PolynomialLiCriterion.Transform
public import PolynomialLiCriterion.Rate
import Mathlib.Tactic

/-!
# Real Li coefficients of general zero multisets

An arbitrary index type retains multiplicities. Only the support of the real
parts must be stable under reflection. No simplicity or strip bound is imposed.
-/

public section
noncomputable section
namespace PolynomialLi
open MathPapers.MertensFareyLi Filter Topology Polynomial
universe u
variable {ι : Type u}

/-- The absolute weight of Bombieri and Lagarias. -/
@[expose] def ZeroSum (ρ : ι → ℂ) : Prop :=
  Summable (fun i ↦ (1 + |(ρ i).re|) / (1 + ‖ρ i‖)^2)

/-- Symmetry of the support of the real parts suffices for the line test. -/
@[expose] def Reflected (ρ : ι → ℂ) : Prop :=
  ∀ i, ∃ j, (ρ j).re = 1 - (ρ i).re

@[expose] def points (ρ : ι → ℂ) (i : ι) : ℂ := liZeroTransform (ρ i)

@[expose] def liSum (ρ : ι → ℂ) : ℕ → ℝ := coeff (points ρ)

variable {ρ : ι → ℂ}

private lemma displacement (z : ℂ) :
    |(1 - liZeroTransform z).re| + ‖1 - liZeroTransform z‖ ^ 2 =
      (1 + |z.re|) / ‖z‖^2 := by
  rw [liZeroTransform, sub_sub_cancel, one_div, Complex.inv_re, Complex.normSq_eq_norm_sq,
    abs_div, abs_of_nonneg (sq_nonneg ‖z‖), norm_inv, inv_pow, ← one_div, ← add_div, add_comm]

/-- Passing between the two standard denominators costs at most a factor of
four off a finite set. Every member is assumed nonzero. -/
theorem admissible_points_iff (h0 : ∀ i, ρ i ≠ 0) :
    Admissible (points ρ) ↔ ZeroSum ρ := by
  let f (i : ι) := (1 + |(ρ i).re|) / ‖ρ i‖^2
  have he (i : ι) : |(1 - points ρ i).re| + ‖1 - points ρ i‖ ^ 2 = f i :=
    displacement _
  constructor
  · intro h
    have hs : Summable f := (h.1.add h.2).congr he
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_) hs
    have hp := norm_pos_iff.mpr (h0 i)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by gcongr; exact le_add_of_nonneg_left zero_le_one)
  · intro hs
    unfold ZeroSum at hs
    have hl := hs.tendsto_cofinite_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)
    have hf : Summable f := by
      refine (hs.mul_left 4).of_norm_bounded_eventually ?_
      filter_upwards [hl] with i hi
      have hp := norm_pos_iff.mpr (h0 i)
      have hr : 1 ≤ ‖ρ i‖ := by
        by_contra! h
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at hi
        nlinarith [abs_nonneg (ρ i).re]
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← mul_div_assoc,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hq : (1 + ‖ρ i‖)^2 ≤ 4 * ‖ρ i‖^2 := by nlinarith
      exact (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 1 + |(ρ i).re|)).trans_eq (by ring)
    constructor
    · exact Summable.of_nonneg_of_le (fun i ↦ abs_nonneg _) (fun i ↦
        (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (he i)) hf
    · exact Summable.of_nonneg_of_le (fun i ↦ sq_nonneg _) (fun i ↦
        (le_add_of_nonneg_left (abs_nonneg _)).trans_eq (he i)) hf

theorem reflected_disk_iff (h0 : ∀ i, ρ i ≠ 0) (hs : Reflected ρ) :
    (∀ i, ‖points ρ i‖ ≤ 1) ↔ ∀ i, (ρ i).re = 1 / 2 := by
  constructor
  · intro h i
    have hge (j : ι) : 1 / 2 ≤ (ρ j).re :=
      le_of_not_gt fun hj ↦ (h j).not_gt ((one_lt_norm_liZeroTransform_iff (h0 j)).2 hj)
    obtain ⟨j,hj⟩ := hs i
    linarith [hge i,hge j]
  · intro h i
    exact ((norm_liZeroTransform_eq_one_iff (h0 i)).2 (h i)).le

theorem multiset_criterion (h0 : ∀ i, ρ i ≠ 0) (hs : Reflected ρ) (hz : ZeroSum ρ)
    {a : ℕ → ℕ} (ha : Sampling.{u} a) :
    Test (liSum ρ) a ↔ ∀ i, (ρ i).re = 1 / 2 :=
  (((admissible_points_iff h0).mpr hz).test_iff ha).trans (reflected_disk_iff h0 hs)

theorem multiset_failure (h0 : ∀ i, ρ i ≠ 0) (hs : Reflected ρ) (hz : ZeroSum ρ)
    (hoff : ¬ ∀ i, (ρ i).re = 1 / 2) :
    ∃ M F, Dominant (points ρ) M F ∧
      ∀ a : ℕ → ℕ, Sampling.{u} a → Failure (liSum ρ) a M F.card := by
  have hw := (admissible_points_iff h0).mpr hz
  have hex : ∃ i, 1 < ‖points ρ i‖ := by
    by_contra! h
    exact hoff ((reflected_disk_iff h0 hs).mp h)
  obtain ⟨M,F,h⟩ := hw.exists_dominant hex
  exact ⟨M,F,h,fun _ ha ↦ h.failure hw ha⟩

end PolynomialLi
