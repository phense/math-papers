-- SPDX-License-Identifier: CC-BY-4.0
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# A uniform bound for the real parts of powers

The hypotheses refer only to the transformed family. Indices distinguish
multiplicities. Taking the real part before summation keeps the linear term
summable even when the complex linear terms fail to converge absolutely.
-/

public section
noncomputable section
namespace PolynomialLi
open Filter Topology Finset
variable {ι : Type*} {w : ι → ℂ}

/-- One real summand at the transformed point z. -/
@[expose] def term (z : ℂ) (n : ℕ) : ℝ := (1 - z^n).re

/-- The real Li sum of the transformed family. -/
@[expose] def coeff (w : ι → ℂ) (n : ℕ) : ℝ := ∑' i, term (w i) n

/-- First real displacement and second absolute moment at 1. -/
@[expose] def Admissible (w : ι → ℂ) : Prop :=
  Summable (fun i ↦ |(1 - w i).re|) ∧ Summable (fun i ↦ ‖1 - w i‖ ^ 2)

/-- A summable majorant independent of n once r > 1 is fixed. -/
@[expose] def weight (r : ℝ) (z : ℂ) : ℝ :=
  (|(1-z).re| + ‖1-z‖ ^ 2 / (r-1)) / (r-1)

theorem Admissible.weight_sum (hw : Admissible w) (r : ℝ) :
    Summable (fun i ↦ weight r (w i)) :=
  (hw.1.add (hw.2.div_const (r-1))).div_const (r-1)

theorem weight_nonneg {r : ℝ} (hr : 1 < r) (z : ℂ) : 0 ≤ weight r z := by
  have := sub_pos.mpr hr
  unfold weight
  positivity

theorem geom_bound {r : ℝ} (hr : 1 < r) {z : ℂ} (hz : ‖z‖ ≤ r) (n : ℕ) :
    ‖1 - z^n‖ ≤ r^n / (r-1) * ‖1-z‖ := by
  rw [norm_sub_rev, ← geom_sum_mul, norm_mul, norm_sub_rev z]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc
    ‖∑ j ∈ range n, z^j‖ ≤ ∑ j ∈ range n, ‖z^j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range n, r^j := sum_le_sum fun j _ ↦ by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hz j
    _ ≤ r^n / (r-1) := by
      rw [geom_sum_eq hr.ne']
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- Unlike a crude Taylor bound, this estimate keeps the exponent r and has no
polynomial factor in n. -/
theorem term_bound {r : ℝ} (hr : 1 < r) {z : ℂ} (hz : ‖z‖ ≤ r) (n : ℕ) :
    |term z n| ≤ r^n * weight r z := by
  have hd := sub_pos.mpr hr
  have hpos : 0 < r := by linarith
  induction n with
  | zero => simpa [term] using weight_nonneg hr z
  | succ n ih =>
    have hid : term z (n+1) =
        term z n + ((1-z).re - ((1-z^n)*(1-z)).re) := by
      rw [term, pow_succ, show 1 - z^n * z = (1-z^n) + ((1-z) - (1-z^n)*(1-z)) by ring,
        Complex.add_re, Complex.sub_re (1-z)]
      rfl
    have herr : |((1-z^n)*(1-z)).re| ≤ r^n * (‖1-z‖ ^ 2 / (r-1)) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (geom_bound hr hz n) (norm_nonneg _)).trans_eq (by ring)
    have hlin : |(1-z).re| ≤ r^n * |(1-z).re| :=
      le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hr.le)
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add ih ((abs_sub _ _).trans (add_le_add hlin herr))).trans_eq ?_
    rw [pow_succ, weight]
    field_simp
    ring

/-- Only finitely many transformed points reach any radius above one. -/
theorem Admissible.finite_above (hw : Admissible w) {r : ℝ} (hr : 1 < r) :
    {i | r ≤ ‖w i‖}.Finite := by
  have ht := hw.2.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (sq_pos_of_pos (sub_pos.mpr hr)))
  refine (eventually_cofinite.mp ht).subset ?_
  intro i hi
  change r ≤ ‖w i‖ at hi
  change ¬ ‖1 - w i‖ ^ 2 < (r - 1) ^ 2
  have h := norm_sub_norm_le (w i) 1
  rw [norm_one, norm_sub_rev] at h
  exact not_lt.mpr (pow_le_pow_left₀ (by linarith) (by linarith) _)

theorem Admissible.summable (hw : Admissible w) (n : ℕ) :
    Summable (fun i ↦ term (w i) n) := by
  have ht := (hw.finite_above (by norm_num : (1 : ℝ) < 2))
  refine ((hw.weight_sum 2).mul_left ((2 : ℝ)^n)).of_norm_bounded_eventually ?_
  filter_upwards [ht.compl_mem_cofinite] with i hi
  rw [Real.norm_eq_abs]
  exact term_bound (by norm_num) (le_of_not_ge hi) n

/-- It is sufficient to control the real summands at orders 1 and 2. -/
theorem admissible_iff_two_terms :
    Admissible w ↔ Summable (fun i ↦ term (w i) 1) ∧ Summable (fun i ↦ term (w i) 2) := by
  refine ⟨fun h ↦ ⟨h.summable 1,h.summable 2⟩, ?_⟩
  rintro ⟨h₁,h₂⟩
  have hre : Summable (fun i ↦ |(1 - w i).re|) := by simpa [term] using h₁.abs
  refine ⟨hre, ?_⟩
  have hsmall := hre.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)
  refine ((hre.mul_left 4).add h₂.abs).of_norm_bounded_eventually ?_
  filter_upwards [hsmall] with i hi
  change |(1 - w i).re| < 1 at hi
  have he : ‖1 - w i‖ ^ 2 =
      2 * (1 - w i).re ^ 2 - 2 * (1 - w i).re + term (w i) 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [term, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, pow_two, Complex.mul_re]
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), he]
  have hs : (1 - w i).re ^ 2 ≤ |(1 - w i).re| := by
    nlinarith [sq_abs (1 - w i).re, abs_nonneg (1 - w i).re]
  linarith [neg_le_abs (1 - w i).re, le_abs_self (term (w i) 2)]

end PolynomialLi
