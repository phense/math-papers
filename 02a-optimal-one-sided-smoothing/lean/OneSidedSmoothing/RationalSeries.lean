module

public import OneSidedSmoothing.RationalValue

/-!
# A series of rational numbers for the exact unrestricted minimum
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


def dyadic (n : ℕ) : ℚ := rationalValue (2^n)

def difference (n : ℕ) : ℚ := dyadic (n+1) - dyadic n

theorem dyadic_bound (n : ℕ) :
    |(dyadic n:ℝ) - seriesValue| ≤ 1/12 * (1/4:ℝ)^n := by
  have hh := rationalValue_error (show 0 < (2:ℕ)^n by positivity)
  rw [dyadic]
  push_cast at hh
  rw [← pow_mul,Nat.mul_comm n, pow_mul,
    (by norm_num : (2:ℝ)^2 = 4),one_div (12 * _),mul_inv] at hh
  simpa only [one_div,inv_pow] using hh

theorem dyadic_limit :
    Tendsto (fun n ↦ (dyadic n:ℝ)) atTop (𝓝 seriesValue) := by
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1:ℝ)/4 < 1)).const_mul (1/12)
  rw [mul_zero] at hh
  have he := squeeze_zero (fun n ↦ abs_nonneg ((dyadic n:ℝ) - seriesValue)) dyadic_bound hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs] using he

theorem difference_summable : Summable (fun n ↦ (difference n:ℝ)) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left
      (5/48)) fun n ↦ ?_
  rw [Real.norm_eq_abs,difference,Rat.cast_sub,abs_le]
  have h₀ := abs_le.mp (dyadic_bound n)
  have h₁ := abs_le.mp (dyadic_bound (n+1))
  rw [pow_succ] at h₁
  constructor <;> linarith

/-- All terms are specified by finite rational arithmetic. The bound at
index n is also the bound on the tail after the first n differences. -/
theorem exact_rational_series :
    J₀ = ((↑(dyadic 0) + ∑' n, (difference n:ℝ) : ℝ) : EReal) ∧
    Summable (fun n ↦ |(difference n:ℝ)|) ∧
    ∀ n : ℕ, |(dyadic n:ℝ) - seriesValue| ≤ (1/12)*(1/4:ℝ)^n := by
  have hh : HasSum (fun n ↦ (difference n:ℝ)) (seriesValue - dyadic 0) := by
    rw [difference_summable.hasSum_iff_tendsto_nat]
    simp only [difference,Rat.cast_sub,Finset.sum_range_sub (fun n ↦ (dyadic n:ℝ))]
    exact dyadic_limit.sub_const _
  refine ⟨?_,?_,dyadic_bound⟩
  · rw [hh.tsum_eq,add_sub_cancel,exact_series.1]
  · simpa only [Real.norm_eq_abs] using difference_summable.norm

end Histogram

end MathPapers.OneSidedSmoothing
