-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, The Mertens Function, Farey Discrepancies, and Li's Criterion
-- (2026), §4, doi:10.5281/zenodo.25693988. The public source revision is 4db1a807.
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# The Li transform

Reflection sends a transformed point to its inverse. The disk condition
determines which side of the critical line the original point occupies.
-/

public section
namespace MathPapers.MertensFareyLi
open scoped ComplexConjugate

/-- The transform `w = 1 - 1 / ρ` has modulus one exactly on the critical line for `ρ ≠ 0`. -/
@[expose] noncomputable def liZeroTransform (ρ : ℂ) : ℂ :=
  1 - 1 / ρ

/-- Complex Li summand `1 - (1 - 1 / ρ)^n`. -/
@[expose] noncomputable def liComplexTerm (n : ℕ) (ρ : ℂ) : ℂ :=
  1 - (liZeroTransform ρ) ^ n

lemma liZeroTransform_def (ρ : ℂ) : liZeroTransform ρ = 1 - 1 / ρ := rfl

lemma liZeroTransform_ne_zero {ρ : ℂ} (hρ1 : ρ ≠ 1) : liZeroTransform ρ ≠ 0 := by
  intro h
  rw [liZeroTransform, sub_eq_zero, one_div] at h
  have h1 : ρ * 1 = ρ * ρ⁻¹ := congrArg (ρ * ·) h
  rcases eq_or_ne ρ 0 with rfl | hρ0
  · simp at h
  · rw [mul_one, mul_inv_cancel₀ hρ0] at h1
    exact hρ1 h1

theorem liZeroTransform_one_sub {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    liZeroTransform (1 - ρ) = (liZeroTransform ρ)⁻¹ := by
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.symm
  rw [liZeroTransform, liZeroTransform]
  field_simp [hρ0, h1ρ]
  ring

theorem liZeroTransform_conj (ρ : ℂ) :
    liZeroTransform (conj ρ) = conj (liZeroTransform ρ) := by
  simp [liZeroTransform]

theorem norm_sq_liZeroTransform {ρ : ℂ} (hρ0 : ρ ≠ 0) :
    ‖liZeroTransform ρ‖ ^ 2 = 1 + (1 - 2 * ρ.re) / ‖ρ‖ ^ 2 := by
  have hρn : ‖ρ‖ ≠ 0 := norm_ne_zero_iff.mpr hρ0
  have hrew : liZeroTransform ρ = (ρ - 1) / ρ := by
    rw [liZeroTransform]; field_simp [hρ0]
  rw [hrew, norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  have hre : (ρ - 1).re = ρ.re - 1 := by simp
  have him : (ρ - 1).im = ρ.im := by simp
  rw [hre, him]
  have hnorm_sq : ρ.re * ρ.re + ρ.im * ρ.im = ‖ρ‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [hnorm_sq]
  field_simp [hρn]
  rw [← hnorm_sq]
  ring

theorem norm_liZeroTransform_eq_one_iff {ρ : ℂ} (hρ0 : ρ ≠ 0) :
    ‖liZeroTransform ρ‖ = 1 ↔ ρ.re = 1 / 2 := by
  have hρn : ‖ρ‖ ≠ 0 := norm_ne_zero_iff.mpr hρ0
  have hsq1 : ‖liZeroTransform ρ‖ = 1 ↔ ‖liZeroTransform ρ‖ ^ 2 = 1 :=
    ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith [norm_nonneg (liZeroTransform ρ)]⟩
  rw [hsq1, norm_sq_liZeroTransform hρ0]
  constructor
  · intro h
    have hdiv : (1 - 2 * ρ.re) / ‖ρ‖ ^ 2 = 0 := by linarith
    rcases div_eq_zero_iff.mp hdiv with hnum | hden
    · linarith
    · exact absurd (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp hden) hρn
  · intro hre
    rw [hre]
    norm_num

theorem one_lt_norm_liZeroTransform_iff {ρ : ℂ} (hρ0 : ρ ≠ 0) :
    1 < ‖liZeroTransform ρ‖ ↔ ρ.re < 1 / 2 := by
  have hnn : 0 ≤ ‖liZeroTransform ρ‖ := norm_nonneg _
  have hρpos : 0 < ‖ρ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hρ0)
  have hsq : 1 < ‖liZeroTransform ρ‖ ↔ 1 < ‖liZeroTransform ρ‖ ^ 2 := by
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [hsq, norm_sq_liZeroTransform hρ0, lt_add_iff_pos_right, div_pos_iff_of_pos_right hρpos]
  constructor <;> intro h <;> linarith

end MathPapers.MertensFareyLi
