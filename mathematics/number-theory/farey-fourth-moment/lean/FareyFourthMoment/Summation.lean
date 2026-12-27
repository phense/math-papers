-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Kernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Summing blocks with opposing second-moment and supremum estimates

The proof requires no decorrelation between the blocks. The weight in the
prefix compensates for its second moment, and in the suffix for its supremum.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment.Dyadic
open Finset Filter MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {f : ℕ → X → ℝ} {r : ℕ → ℝ} {P Q : ℝ}

private def major (s : Finset ℕ) (f : ℕ → X → ℝ) (j : ℕ) (x : X) :=
  A * ∑ k ∈ lower s j, f k x ^ 2 / w j k

private lemma major_integrable (s : Finset ℕ) (j : ℕ)
    (hi : ∀ k, Integrable (fun x ↦ f k x ^ 2) μ) :
    Integrable (major s f j) μ :=
  (integrable_finsetSum _ (fun k _ ↦ (hi k).div_const (w j k))).const_mul A

omit [MeasurableSpace X] in
private lemma prefix_sq (s : Finset ℕ) (j : ℕ) (f : ℕ → X → ℝ) (x : X) :
    (∑ k ∈ lower s j, |f k x|)^2 ≤ major s f j x := by
  simpa only [major, sq_abs] using weighted_sq (lower s j) j (fun k ↦ |f k x|)

private lemma prefix_integral (s : Finset ℕ) (j : ℕ)
    (hi : ∀ k, Integrable (fun x ↦ f k x ^ 2) μ) (hq : 0 ≤ Q)
    (hb : ∀ k, (∫ x, f k x ^ 2 ∂μ) ≤ Q * r k ^ 2 * scale k ^ 2) :
    (∫ x, major s f j x ∂μ) ≤ A * (Q * scale j ^ 2 * average s r j) := by
  unfold major
  rw [integral_const_mul, integral_finsetSum _
    (fun k _ ↦ (hi k).div_const (w j k)), average]
  conv_rhs => rhs; rw [mul_sum]
  apply mul_le_mul_of_nonneg_left _ A_pos.le
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (· ≤ j) s)
    (fun k _ _ ↦ mul_nonneg (by positivity) (mul_nonneg (w_pos j k).le (sq_nonneg (r k)))))
  apply sum_le_sum
  intro k hk
  rw [integral_div]
  refine (div_le_div_of_nonneg_right (hb k) (w_pos j k).le).trans_eq ?_
  have hj := scale_pos j
  have hk' := scale_pos k
  rw [w_lower (mem_filter.mp hk).2]
  field_simp

omit [MeasurableSpace X] in
private lemma suffix (s : Finset ℕ) (j : ℕ) (x : X)
    (hu : ∀ k x, |f k x| ≤ P * r k / scale k) :
    (∑ k ∈ upper s j, |f k x|)^2 ≤ A * (P ^ 2 / scale j ^ 2 * average s r j) := by
  rw [average, mul_sum]
  refine (weighted_sq (upper s j) j (fun k ↦ |f k x|)).trans (mul_le_mul_of_nonneg_left ((sum_le_sum ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset (j ≤ ·) s)
      (fun k _ _ ↦ mul_nonneg (by positivity) (mul_nonneg (w_pos j k).le (sq_nonneg _))))) A_pos.le)
  intro k hk
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hu k x) 2)
    (w_pos j k).le).trans_eq ?_
  have hj := scale_pos j
  have hk' := scale_pos k
  rw [w_upper (mem_filter.mp hk).2]
  field_simp

/-- An ℓ⁴ bound with a constant independent of the number and positions of the scales. -/
theorem sum_fourth (s : Finset ℕ) (hi : ∀ k, Integrable (fun x ↦ f k x ^ 2) μ)
    (hq : 0 ≤ Q) (hb : ∀ k, (∫ x, f k x ^ 2 ∂μ) ≤ Q * r k ^ 2 * scale k ^ 2)
    (hu : ∀ k x, |f k x| ≤ P * r k / scale k) :
    (∫ x, (∑ j ∈ s, f j x) ^ 4 ∂μ) ≤
      16 * A ^ 4 * P ^ 2 * Q * ∑ j ∈ s, r j ^ 4 := by
  let R (j : ℕ) := A * (P ^ 2 / scale j ^ 2 * average s r j)
  have hr (j : ℕ) : 0 ≤ R j := mul_nonneg A_pos.le
    (mul_nonneg (by positivity) (average_nonneg s r j))
  have hi' (j : ℕ) : Integrable (fun x ↦ major s f j x * R j) μ :=
    (major_integrable s j hi).mul_const _
  calc
    _ ≤ ∫ x, 16 * ∑ j ∈ s, major s f j x * R j ∂μ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦ by
        change 0 ≤ (∑ j ∈ s, f j x)^4
        positivity) ((integrable_finsetSum s fun i _ ↦ hi' i).const_mul _) ?_
      refine Eventually.of_forall fun x ↦ (median_bound s (fun j ↦ f j x)).trans ?_
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ ?_) (by norm_num)
      exact mul_le_mul (prefix_sq s j f x) (suffix s j x hu) (sq_nonneg _)
        ((sq_nonneg _).trans (prefix_sq s j f x))
    _ = 16 * ∑ j ∈ s, (∫ x, major s f j x ∂μ) * R j := by
      rw [integral_const_mul, integral_finsetSum s (fun j _ ↦ hi' j)]
      simp only [integral_mul_const]
    _ ≤ 16 * ∑ j ∈ s, (A ^ 2 * P ^ 2 * Q) * average s r j ^ 2 := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ ?_) (by norm_num)
      refine (mul_le_mul_of_nonneg_right (prefix_integral s j hi hq hb) (hr j)).trans_eq ?_
      have hj := scale_pos j
      dsimp only [R]
      field_simp
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (average_sq s r)
        (by positivity : 0 ≤ A^2 * P^2 * Q)) (by norm_num : (0 : ℝ) ≤ 16)).trans_eq ?_
      ring

end FareyFourthMoment.Dyadic
