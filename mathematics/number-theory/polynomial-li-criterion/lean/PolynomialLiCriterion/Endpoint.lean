-- SPDX-License-Identifier: CC-BY-4.0
module

public import PolynomialLiCriterion.Polygon
import Mathlib.Tactic

/-!
# Why the threshold is strict

When every transformed point outside the maximal circle lies in the closed
unit disk, the additive constant from the maximal circle prevents equality.
-/

public section
noncomputable section
namespace PolynomialLi
open MathPapers.MertensFareyLi

theorem Dominant.endpoint {ι : Type*} {w : ι → ℂ} {M : ℝ} {F : Finset ι}
    (h : Dominant w M F) (hw : Admissible w) (hs : ∀ i ∉ F, ‖w i‖ ≤ 1) (n : ℕ) :
    -(F.card : ℝ) * M^n < coeff w n := by
  classical
  have ht : 0 ≤ ∑' i : {i // i ∉ F}, term (w i.val) n := by
    refine tsum_nonneg fun i ↦ ?_
    rw [term, Complex.sub_re, Complex.one_re]
    refine sub_nonneg.mpr ((Complex.re_le_norm _).trans ?_)
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hs i i.property)
  rw [coeff, ← (hw.summable n).sum_add_tsum_subtype_compl F, h.sum_eq]
  have hD : 0 < (F.card : ℝ) := by exact_mod_cast h.nonempty.card_pos
  have hmul := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h.abs_signal n)) (pow_pos h.pos n).le
  linarith

/-- Even a finite conjugation- and reflection-invariant multiset of nonreal
points in the open strip can miss the threshold D at every single order. -/
theorem endpoint_example :
    ∃ (ρ : Polygon.Idx 1 → ℂ) (M : ℝ) (F : Finset (Polygon.Idx 1)), StripFamily ρ ∧ Dominant (points ρ) M F ∧
      ∀ n : ℕ, -(F.card : ℝ) * M^n < liSum ρ n := by
  obtain ⟨R,hR,hr⟩ := Polygon.radius 1
  let ρ := Polygon.family (m := 1) R
  have hs : StripFamily ρ := Polygon.strip_family hR hr
  have hw : Admissible (points ρ) := (admissible_points_iff hs.nonzero).mpr
    (hasSum_fintype _).summable
  have he (j : ZMod 1) (b : Bool) : ‖points ρ (false,b,j)‖ = R := by
    cases b <;> simp only [points, ρ, Polygon.family, Polygon.orbit, liZeroTransform_conj,
      Complex.norm_conj, Polygon.transform_primary, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hR), Polygon.norm_phase, mul_one]
  have hright (b : Bool) (j : ZMod 1) : ‖points ρ (true,b,j)‖ ≤ 1 := by
    apply le_of_not_gt
    intro hg
    have hleft := (one_lt_norm_liZeroTransform_iff (hs.nonzero (true,b,j))).mp hg
    have hh := (hr j).2
    cases b <;> simp only [ρ, Polygon.family, Polygon.orbit, Complex.sub_re, Complex.one_re,
      Complex.conj_re] at hleft <;> linarith
  obtain ⟨M,F,h⟩ := hw.exists_dominant ⟨(false,false,0),by rwa [he]⟩
  have hm : R = M := by
    obtain ⟨⟨b,c,j⟩,hj⟩ := h.greatest.1
    cases b
    · exact (he _ _).symm.trans hj
    · exact (h.large.not_ge (hj ▸ hright c j)).elim
  refine ⟨ρ,M,F,hs,h,h.endpoint hw ?_⟩
  rintro ⟨b,c,j⟩ hi
  cases b
  · exact (hi ((h.mem _).mpr ((he _ _).trans hm))).elim
  · exact hright c j

end PolynomialLi
