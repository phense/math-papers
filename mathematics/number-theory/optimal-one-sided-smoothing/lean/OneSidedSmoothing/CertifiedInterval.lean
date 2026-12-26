module

public import OneSidedSmoothing.PrimalData
public import OneSidedSmoothing.VerifiedLower

/-!
# A two-sided rational enclosure within three millionths
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram

open Trial

theorem checked_upper : seriesValue < 6123935/10000000 := by
  have hn : ∀ x ∈ lengths, 0 ≤ x := by simpa [positive] using lengths_nonnegative
  have hp : (0:ℝ) < total lengths := by rw [lengths_total]; norm_num
  have hm : 2*total (tails heights) - (100000000000000:ℝ) ≤ 2*100000000000000*128 := by
    exact_mod_cast heights_mean.le
  have hh := integer_primal (a := 128) (M := 100000000000000) (D := 100000000000000)
    (k := 13) (b := 2^192) (y := heights) (u := rootTrial) (v := reciprocal)
    (R := 1000000000000000000) (w := scaledProduct) (z := checkProduct)
    hn hp rfl heights_total (by norm_num) hm root_total reciprocal_total
    (by norm_num) (by norm_num) check_capacity scaled_capacity rfl rfl root_capacity
    product_capacity lower_root lower_scaled residual_length residual_total
  refine lt_of_le_of_lt hh ?_
  rw [show (4:ℝ) = 2^2 by norm_num,show (128:ℝ) = 2^7 by norm_num,log_pow,log_pow]
  norm_num
  linarith only [log_two_lt_d9]

theorem certified_interval :
    6123905/10000000 < seriesValue ∧ seriesValue < 6123935/10000000 :=
  ⟨checked_lower,checked_upper⟩

end Histogram

end MathPapers.OneSidedSmoothing
