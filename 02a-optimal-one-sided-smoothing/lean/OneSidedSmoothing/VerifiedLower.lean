module

public import OneSidedSmoothing.DualData
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A certified rational lower bound of the unrestricted optimum
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


theorem checked_lower : 6123905/10000000 < seriesValue := by
  have hh := integer_dual (a := 256) (N := 1536) (k := 14) (m := 6144)
    (n := 7680) (b := 2^136) (l := coefficients)
    (M := 1000000000000000) (s := 5272923791004518) (e := 23851797469437676536344)
    (R := 1000000000000000000) (A := 5319080144694368468208825580134460) (B := 1953124303356636323906978840576)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by rw [data_length]; decide) (by rw [data_length]; decide)
    data_mass data_size data_capacity correlation_capacity passes fee_total
  refine lt_of_lt_of_le ?_ hh
  rw [show (4:ℝ) = 2^2 by norm_num,show (256:ℝ) = 2^8 by norm_num,log_pow,log_pow]
  norm_num
  linarith only [log_two_gt_d9]

end Histogram

end MathPapers.OneSidedSmoothing
