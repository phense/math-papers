-- SPDX-License-Identifier: CC-BY-4.0
module

public import PolynomialLiCriterion.Obstruction
import Mathlib.Tactic

/-!
# Reflection and conjugation of the polygon

The full family contains 4m points counted with multiplicity. Its power sum
vanishes on every index prime to, or more generally not divisible by, m.
-/

public section
noncomputable section
namespace PolynomialLi.Polygon
open MathPapers.MertensFareyLi Filter Topology Polynomial
open scoped ComplexConjugate

/-- Two independent involutions acting on a single point. -/
@[expose] def orbit (z : ℂ) : Bool → Bool → ℂ
  | false, false => z
  | false, true => conj z
  | true, false => 1 - z
  | true, true => 1 - conj z

abbrev Idx (m : ℕ) := Bool × Bool × ZMod m

variable {m : ℕ} [NeZero m] {R : ℝ}

@[expose] def family (R : ℝ) (i : Idx m) : ℂ :=
  orbit (primary R i.2.2) i.1 i.2.1

theorem strip_family (hR : 1 < R)
    (h : ∀ j : ZMod m, 0 < (primary R j).re ∧ (primary R j).re < 1 / 2) :
    StripFamily (family (m := m) R) := by
  let e := Equiv.swap false true
  constructor
  · rintro ⟨b,c,j⟩
    obtain ⟨hl,hu⟩ := h j
    cases b <;> cases c <;> simp only [family, orbit, Complex.sub_re, Complex.one_re,
      Complex.conj_re] <;> constructor <;> linarith
  · rintro ⟨b,c,j⟩
    have hn := primary_nonreal (zero_lt_one.trans hR) j
    cases b <;> cases c <;> simp [family, orbit, hn]
  · refine ⟨Equiv.prodCongr e (Equiv.refl _), ?_⟩
    rintro ⟨b,c,j⟩
    cases b <;> cases c <;> simp [family, e, orbit]
  · refine ⟨Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr e (Equiv.refl _)), ?_⟩
    rintro ⟨b,c,j⟩
    cases b <;> cases c <;> simp [family, e, orbit]

theorem off_line (h : ∀ j : ZMod m, 0 < (primary R j).re ∧ (primary R j).re < 1 / 2) :
    ∀ i : Idx m, (family R i).re ≠ 1 / 2 := by
  rintro ⟨b,c,j⟩
  have hh := (h j).2
  cases b <;> cases c <;> simp only [family, orbit, Complex.sub_re, Complex.one_re,
    Complex.conj_re] <;> linarith

theorem sum_inv_powers (R : ℝ) {n : ℕ} (hn : ¬ m ∣ n) :
    ∑ j : ZMod m, (((R : ℂ) * phase j)⁻¹)^n = 0 := by
  have he (j : ZMod m) : ((R : ℂ) * phase j)⁻¹ = conj (((R⁻¹ : ℝ) : ℂ) * phase j) := by
    rw [mul_inv, Complex.inv_eq_conj (norm_phase j), map_mul, Complex.conj_ofReal,
      Complex.ofReal_inv]
  simp only [he, ← map_pow, ← map_sum, sum_powers _ hn, map_zero]

theorem sum_transforms (hR : 1 < R)
    (h : ∀ j : ZMod m, 0 < (primary R j).re ∧ (primary R j).re < 1 / 2)
    {n : ℕ} (hn : ¬ m ∣ n) :
    ∑ i : Idx m, (points (family R) i)^n = 0 := by
  have hs := strip_family hR h
  have hid (j : ZMod m) (b : Bool) :
      liZeroTransform (orbit (primary R j) true b) =
        (liZeroTransform (orbit (primary R j) false b))⁻¹ := by
    have hne : orbit (primary R j) false b ≠ 1 := by
      have hh := (hs.strip (false,b,j)).2
      change (orbit (primary R j) false b).re < 1 at hh
      intro he
      rw [he, Complex.one_re] at hh
      exact lt_irrefl _ hh
    have he : orbit (primary R j) true b = 1 - orbit (primary R j) false b := by
      cases b <;> rfl
    rw [he]
    exact liZeroTransform_one_sub (hs.nonzero (false,b,j)) hne
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  cases b <;> cases c <;>
    simp only [points, family, hid] <;>
    simp only [orbit, liZeroTransform_conj, transform_primary, ← map_inv₀,
      ← map_pow, ← map_sum, sum_powers _ hn, sum_inv_powers _ hn, map_zero]

theorem liSum_eq_card (hR : 1 < R)
    (h : ∀ j : ZMod m, 0 < (primary R j).re ∧ (primary R j).re < 1 / 2)
    {n : ℕ} (hn : ¬ m ∣ n) : liSum (family (m := m) R) n = 4 * (m : ℝ) := by
  rw [liSum, coeff, tsum_fintype]
  simp only [term, Complex.sub_re, Complex.one_re, Finset.sum_sub_distrib,
    ← Complex.re_sum, sum_transforms hR h hn, Complex.zero_re, sub_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, Idx, Fintype.card_prod, Fintype.card_bool, ZMod.card]
  push_cast
  ring

end PolynomialLi.Polygon
