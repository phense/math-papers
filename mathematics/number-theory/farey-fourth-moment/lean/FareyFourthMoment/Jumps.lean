-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.SecondMoment
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# An exact fourth-moment formula for numerical checks

The piecewise integration follows the second-moment calculation of Peter Hense [1, Section 3].
At the end of each piece we sum the jump of the fifth-power primitive.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open MeasureTheory SecondMoment

def jumpMidpoint (N i : ℕ) : ℝ :=
  (i : ℝ) - (Rat.fareyCard N : ℝ) * (Rat.fareyElem N i : ℝ) - 1/2

def jumpPolynomial (z : ℝ) := z^4 + z^2/2 + 1/80

theorem jump_identity (u : ℝ) : u^5 - (u-1)^5 = 5 * jumpPolynomial (u-1/2) := by
  unfold jumpPolynomial
  ring

private lemma intervalIntegrable_fareyDiscrepancy_fourth (N : ℕ) (u v : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ (Rat.fareyDiscrepancy N x) ^ 4) volume u v := by
  refine intervalIntegrable_of_measurable_bound (fun x : ℝ ↦ (Rat.fareyDiscrepancy N x) ^ 4)
    (Measurable.pow_const (measurable_fareyDiscrepancy N) 4) u v
    (((Rat.fareyCard N : ℝ) + (max |u| |v|) * (Rat.fareyCard N : ℝ)) ^ 4) fun x hx ↦ ?_
  have hx_abs : |x| ≤ max |u| |v| := by
    rcases Set.mem_uIcc.mp hx with ⟨hux, hxv⟩ | ⟨hvx, hxu⟩
    · exact abs_le.mpr ⟨by linarith [neg_le_abs u, le_max_left |u| |v|],
        by linarith [le_abs_self v, le_max_right |u| |v|]⟩
    · exact abs_le.mpr ⟨by linarith [neg_le_abs v, le_max_right |u| |v|],
        by linarith [le_abs_self u, le_max_left |u| |v|]⟩
  have hbd : |Rat.fareyDiscrepancy N x| ≤ (Rat.fareyCard N : ℝ) + (max |u| |v|) * (Rat.fareyCard N : ℝ) :=
    (abs_fareyDiscrepancy_le N x).trans (by gcongr)
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hbd 4

theorem fourth_jump_formula {N : ℕ} (hN : 1 ≤ N) :
    (∫ x in (0 : ℝ)..1, Rat.fareyDiscrepancy N x ^ 4) =
      (∑ i ∈ Finset.Icc 1 (Rat.fareyCard N), jumpPolynomial (jumpMidpoint N i)) /
        (Rat.fareyCard N : ℝ) := by
  let A : ℕ := Rat.fareyCard N
  have hA_pos : (0 : ℝ) < A := by exact_mod_cast Rat.fareyCard_pos hN
  have hpart : ∫ x in (0 : ℝ)..1, (Rat.fareyDiscrepancy N x) ^ 4 =
      ∑ k ∈ Finset.range A,
        ∫ x in (Rat.fareyElem N k : ℝ)..(Rat.fareyElem N (k + 1) : ℝ),
          (Rat.fareyDiscrepancy N x) ^ 4 := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun x ↦ (Rat.fareyDiscrepancy N x) ^ 4)
      (a := fun k : ℕ ↦ (Rat.fareyElem N k : ℝ)) (n := A)
      fun k _ ↦ intervalIntegrable_fareyDiscrepancy_fourth N _ _
    dsimp only [A] at hsum
    simp only [Rat.fareyElem_zero, Rat.cast_zero, Rat.fareyElem_fareyCard hN, Rat.cast_one] at hsum
    exact hsum.symm
  have hpiece : ∀ k ∈ Finset.range A,
      ∫ x in (Rat.fareyElem N k : ℝ)..(Rat.fareyElem N (k + 1) : ℝ), (Rat.fareyDiscrepancy N x) ^ 4 =
        ∫ x in (Rat.fareyElem N k : ℝ)..(Rat.fareyElem N (k + 1) : ℝ),
          ((k : ℝ) - (A : ℝ) * x) ^ 4 := by
    intro k hk
    have hk_lt : k < A := Finset.mem_range.mp hk
    have hle : (Rat.fareyElem N k : ℝ) ≤ (Rat.fareyElem N (k + 1) : ℝ) :=
      Rat.cast_le.mpr ((Rat.strictMonoOn_fareyElem hN).monotoneOn hk_lt.le hk_lt (Nat.le_succ k))
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [fareyDiscrepancy_eq_on_Ioo hN hk_lt hx]
  let u : ℕ → ℝ := fun k ↦ (k : ℝ) - (A : ℝ) * (Rat.fareyElem N k : ℝ)
  have hu0 : u 0 = 0 := by simp [u, Rat.fareyElem_zero]
  have huA : u A = 0 := by
    dsimp only [u, A]
    rw [Rat.fareyElem_fareyCard hN, Rat.cast_one, mul_one, sub_self]
  have hpiece_eval : ∀ k ∈ Finset.range A,
      ∫ x in (Rat.fareyElem N k : ℝ)..(Rat.fareyElem N (k + 1) : ℝ),
          ((k : ℝ) - (A : ℝ) * x) ^ 4 =
        (u k ^ 5 - (u (k + 1) - 1) ^ 5) / (5 * (A : ℝ)) := by
    intro k _
    have hd : ∀ x ∈ Set.uIcc (Rat.fareyElem N k : ℝ) (Rat.fareyElem N (k + 1) : ℝ),
        HasDerivAt (fun t : ℝ ↦ -(((k : ℝ) - (A : ℝ) * t) ^ 5) / (5 * (A : ℝ)))
          (((k : ℝ) - (A : ℝ) * x) ^ 4) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (k : ℝ) - (A : ℝ) * t) (-(A : ℝ)) x := by
        simpa using (hasDerivAt_const x (k : ℝ)).fun_sub ((hasDerivAt_id x).const_mul (A : ℝ))
      have h2 := ((h1.pow 5).neg).div_const (5 * (A : ℝ))
      refine h2.congr_deriv ?_
      field_simp [hA_pos.ne']
      norm_num; ring
    have hcont : Continuous (fun x : ℝ ↦ ((k : ℝ) - (A : ℝ) * x) ^ 4) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    dsimp only [u]
    have hdiff : ((k : ℝ) - (A : ℝ) * (Rat.fareyElem N (k + 1) : ℝ)) =
        (((k + 1 : ℕ) : ℝ) - (A : ℝ) * (Rat.fareyElem N (k + 1) : ℝ)) - 1 := by
      push_cast; ring
    rw [hdiff]
    ring
  rw [hpart, Finset.sum_congr rfl fun k hk ↦ (hpiece k hk).trans (hpiece_eval k hk),
    ← Finset.sum_div]
  have hj : ∑ k ∈ Finset.range A, (u k ^ 5 - (u (k + 1) - 1) ^ 5) =
      5 * ∑ i ∈ Finset.Icc 1 A, jumpPolynomial (jumpMidpoint N i) := by
    have hz : ∑ k ∈ Finset.range A, (u (k+1)^5 - u k^5) = 0 := by
      rw [Finset.sum_range_sub (fun k ↦ u k ^ 5),hu0,huA,sub_self]
    rw [← add_zero (∑ k ∈ Finset.range A, (u k ^ 5 - (u (k + 1) - 1) ^ 5)),
      ← hz, ← Finset.sum_add_distrib, sum_Icc_one_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change _ = 5 * jumpPolynomial (u (k + 1) - 1/2)
    rw [← jump_identity]
    ring
  rw [hj]
  change 5 * _ / (5 * (A : ℝ)) = _ / (A : ℝ)
  field_simp
  rfl

end FareyFourthMoment
