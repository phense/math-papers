-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.RootAngle. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.RootGeometry

/-!
# An elementary sector bound from a single tangent to the square root
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Causal

variable {r n b c y : ℝ}

theorem angle_low (hc : 12/17 ≤ c) (hu : r ≤ 1) :
    2 + r^2/4 + (r-3)*c + 2*r*(1-r) ≤ 9*r/5 := by
  nlinarith only [mul_nonneg (show 0 ≤ 3-r by linarith) (sub_nonneg.mpr hc),
    sq_nonneg (r-22/85)]

theorem angle_high (hc : 12/17 ≤ c) (hv : c ≤ 1) (hr : 1 ≤ r) (hu : r ≤ 2) :
    2 + r^2/4 + (r-3)*c ≤ 9*r/5 := by
  nlinarith only [hc,hr,mul_le_mul_of_nonneg_left hv (zero_le_one.trans hr),
    mul_le_mul_of_nonneg_left hu (zero_le_one.trans hr)]

theorem real_sector (hr : 0 < r) (hu : r ≤ 2) (hc : 12/17 ≤ c) (hv : c ≤ 1)
    (hn : 0 ≤ n)
    (hk : 1-c^2 ≤ n) (hb : r*b = n*c-2*r*(1-c^2))
    (hs : (r*y)^2 = n^2 + r^2*(n^2/4+n*b)) :
    y ≤ n*(9/10+c/r)+b/2 := by
  have ha : 2*r*y ≤ n*(2+r^2/4) + r^2*b := by
    rcases hn.eq_or_lt with he|he
    · rw [← he] at hs ⊢
      have hz : y = 0 := by
        have h : (r*y)^2 = 0 := by simpa using hs
        exact (mul_eq_zero.mp (sq_eq_zero_iff.mp h)).resolve_left hr.ne'
      rw [hz]
      have ht : c^2 = 1 := by nlinarith
      rw [ht,← he] at hb
      nlinarith [congrArg (r*·) hb]
    apply le_of_mul_le_mul_left _ he
    nlinarith only [hs,sq_nonneg (r*y-n)]
  have hd : n*(2+r^2/4+(r-3)*c)+2*r*(1-r)*(1-c^2) ≤ 9*r/5*n := by
    rcases le_total r 1 with h|h
    · have hp := mul_le_mul_of_nonneg_left hk (show 0 ≤ 2*r*(1-r) by
        have := sub_nonneg.mpr h; positivity)
      linarith only [hp,mul_le_mul_of_nonneg_right (angle_low hc h) hn]
    have hp := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*r) (sub_nonpos.mpr h))
      (show 0 ≤ 1-c^2 by nlinarith only [hc,hv])
    linarith only [hp,mul_le_mul_of_nonneg_right (angle_high hc hv h hu) hn]
  have hx : 2*r*y ≤ 2*r*(n*(9/10+c/r)+b/2) := by
    rw [show 2*r*(n*(9/10+c/r)+b/2) = 9*r/5*n+2*n*c+r*b by field_simp;ring]
    linarith only [hd,ha,congrArg ((r-1)*·) hb]
  exact le_of_mul_le_mul_left hx (by positivity)

end Causal

end MathPapers.FiniteBandFourierOptimization
