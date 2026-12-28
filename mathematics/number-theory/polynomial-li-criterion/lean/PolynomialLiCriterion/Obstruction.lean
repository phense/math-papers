-- SPDX-License-Identifier: CC-BY-4.0
module

public import PolynomialLiCriterion.Modular
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic

/-!
# Finite obstructions to a universal Li test

A rotated regular polygon avoids both real phases. For radii just above one,
the inverse transforms and their reflections all lie in the open strip.
Character orthogonality makes every positive sample with a missing modulus
equal to the cardinality of the multiset.
-/

public section
noncomputable section
namespace PolynomialLi
open MathPapers.MertensFareyLi Filter Topology Polynomial
open scoped ComplexConjugate

/-- Symmetry with multiplicities, and nonreal points in the open critical strip. -/
structure StripFamily {ι : Type*} (ρ : ι → ℂ) : Prop where
  strip : ∀ i, 0 < (ρ i).re ∧ (ρ i).re < 1
  nonreal : ∀ i, (ρ i).im ≠ 0
  reflection : ∃ e : ι ≃ ι, ∀ i, ρ (e i) = 1 - ρ i
  conjugation : ∃ e : ι ≃ ι, ∀ i, ρ (e i) = conj (ρ i)

theorem StripFamily.nonzero {ι : Type*} {ρ : ι → ℂ} (h : StripFamily ρ) (i : ι) :
    ρ i ≠ 0 := fun he ↦ h.nonreal i (by rw [he]; rfl)

theorem StripFamily.reflected {ι : Type*} {ρ : ι → ℂ} (h : StripFamily ρ) :
    Reflected ρ := by
  obtain ⟨e,he⟩ := h.reflection
  exact fun i ↦ ⟨e i, by rw [he, Complex.sub_re, Complex.one_re]⟩

namespace Polygon
variable {m : ℕ} [NeZero m]

/-- Rotate the m-th roots by a primitive (4m)-th root. -/
@[expose] def phase (j : ZMod m) : ℂ :=
  ZMod.stdAddChar (1 : ZMod (4*m)) * ZMod.stdAddChar j

theorem norm_phase (j : ZMod m) : ‖phase j‖ = 1 := by
  simp only [phase, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]

theorem phase_pow_ne (j : ZMod m) : phase j ^ (2*m) ≠ 1 := by
  have hm : 0 < m := NeZero.pos _
  have he : ZMod.stdAddChar j ^ (2*m) = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_self,
      mul_zero, zero_mul, AddChar.map_zero_eq_one]
  rw [phase, mul_pow, he, mul_one, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  intro h
  have hz : ((2*m : ℕ) : ZMod (4*m)) = 0 :=
    ZMod.injective_stdAddChar (by rw [AddChar.map_zero_eq_one]; exact h)
  exact (not_le_of_gt (by omega : 2*m < 4*m))
    (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hz))

theorem phase_nonreal (j : ZMod m) : (phase j).im ≠ 0 := by
  intro hi
  have he : (phase j)⁻¹ = phase j :=
    (Complex.inv_eq_conj (norm_phase j)).trans (Complex.conj_eq_iff_im.mpr hi)
  have hn : phase j ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_phase]; norm_num)
  have hs : phase j ^ 2 = 1 := by
    simpa only [he, sq] using inv_mul_cancel₀ hn
  exact phase_pow_ne j (by rw [pow_mul, hs, one_pow])

theorem sum_powers (r : ℂ) {n : ℕ} (hn : ¬ m ∣ n) :
    ∑ j : ZMod m, (r * phase j)^n = 0 := by
  have h : (n : ZMod m) ≠ 0 := mt (ZMod.natCast_eq_zero_iff n m).mp hn
  have hs : ∑ j : ZMod m, ZMod.stdAddChar j ^ n = 0 := by
    have hc := AddChar.sum_mulShift (n : ZMod m) (ZMod.isPrimitive_stdAddChar m)
    rw [ite_eq_right h, Nat.cast_zero] at hc
    refine Eq.trans ?_ hc
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
  simp only [phase, mul_pow, ← Finset.mul_sum, hs, mul_zero]

@[expose] def primary (R : ℝ) (j : ZMod m) : ℂ := (1 - (R : ℂ) * phase j)⁻¹

theorem transform_primary (R : ℝ) (j : ZMod m) :
    liZeroTransform (primary R j) = (R : ℂ) * phase j := by
  rw [liZeroTransform, primary, one_div, inv_inv, sub_sub_cancel]

theorem primary_nonreal {R : ℝ} (hR : 0 < R) (j : ZMod m) : (primary R j).im ≠ 0 := by
  intro h
  have hc := liZeroTransform_conj (primary R j)
  rw [Complex.conj_eq_iff_im.mpr h, transform_primary] at hc
  have hzero := Complex.conj_eq_iff_im.mp hc.symm
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hzero
  exact mul_ne_zero hR.ne' (phase_nonreal j) hzero

theorem radius (m : ℕ) [NeZero m] :
    ∃ R : ℝ, 1 < R ∧ ∀ j : ZMod m, 0 < (primary R j).re ∧ (primary R j).re < 1 / 2 := by
  have hp : ∀ᶠ R : ℝ in 𝓝[>] 1, ∀ j : ZMod m, 0 < (primary R j).re := by
    refine eventually_all.mpr fun j ↦ ?_
    have hne : 1 - (1 : ℝ) * phase j ≠ 0 := by
      simp only [Complex.ofReal_one, one_mul, sub_ne_zero]
      exact fun he ↦ phase_nonreal j (by rw [← he]; rfl)
    have hc : ContinuousAt (fun R : ℝ ↦ (primary R j).re) 1 := by
      unfold primary
      fun_prop (disch := assumption)
    have hz : primary 1 j ≠ 0 := inv_ne_zero hne
    have hhalf := (norm_liZeroTransform_eq_one_iff hz).mp
      (by rw [transform_primary, Complex.ofReal_one, one_mul, norm_phase])
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt
      (by simpa only [hhalf] using (by norm_num : (0 : ℝ) < 1 / 2))
  have hgt : ∀ᶠ R : ℝ in 𝓝[>] 1, 1 < R := self_mem_nhdsWithin
  obtain ⟨R,hR,hr⟩ := (hgt.and hp).exists
  refine ⟨R,hR, fun j ↦ ⟨hr j,?_⟩⟩
  have hn : primary R j ≠ 0 := by
    intro he
    have h := hr j
    rw [he, Complex.zero_re] at h
    exact lt_irrefl _ h
  rw [← one_lt_norm_liZeroTransform_iff hn, transform_primary, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hR), norm_phase, mul_one]
  exact hR

end Polygon
end PolynomialLi
