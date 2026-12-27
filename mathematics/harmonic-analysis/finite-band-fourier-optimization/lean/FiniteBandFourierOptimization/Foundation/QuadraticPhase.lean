-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.QuadraticPhase. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Phase

/-!
# Quadratic control at the origin and boundedness on the whole disk
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Regularity

theorem quadratic_error (z : ℂ) : ‖Cubic.remainder z (phase z)‖ ≤ 4*‖z‖^2 := by
  let D := phase z
  have hn : D.re^2 + D.im^2 = 1 := by rw [← Cubic.norm_sq,show ‖D‖ = 1 from phase_norm _,one_pow]
  have hs : ‖1-D‖^2 = 2*(1-D.re) := by
    rw [Cubic.norm_sq,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    nlinarith
  have hl : |1-D.re| ≤ 2*‖z‖^2 := by
    rw [abs_of_nonneg (by simpa [D,phase_norm] using Complex.re_le_norm D :
      0 ≤ 1-D.re)]
    nlinarith [show ‖1-D‖^2 ≤ (2*‖z‖)^2 from
        pow_le_pow_left₀ (norm_nonneg _) (phase_bound z) 2]
  have hd : |D.im| ≤ 2*‖z‖ := by
    simpa using (Complex.abs_im_le_norm (1-D)).trans (phase_bound z)
  have he : |‖1-z‖-1| ≤ ‖z‖ := by simpa using abs_norm_sub_norm_le (1-z) 1
  have hi : |-D.im-z.im| ≤ 2*‖z‖^2 := by
    have hh := congrArg Complex.im (phase_mul z)
    rw [Complex.sub_im,Complex.one_im,Complex.im_ofReal_mul] at hh
    rw [show -D.im-z.im = (‖1-z‖-1)*D.im by unfold D; linarith,abs_mul]
    exact (mul_le_mul he hd (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Cubic.remainder, Complex.sub_re, Complex.sub_im,Complex.conj_re,Complex.conj_im,
    Complex.one_re,Complex.one_im,Complex.div_ofNat_re,Complex.div_ofNat_im,sub_self,zero_div,
    sub_zero,zero_sub,show (z.im - -z.im)/2 = z.im by ring]
  change |1-D.re| + |-D.im-z.im| ≤ _
  linarith

end Regularity

end MathPapers.FiniteBandFourierOptimization
