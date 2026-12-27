-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.Cubic. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Bernstein

/-!
# The cubic correction on the closed unit disk
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cubic

/-- The subtracted linear term is exactly the odd part of the density. -/
def remainder (z D : ℂ) : ℂ := 1 - D - (z - conj z)/2

def correction (z : ℂ) : ℂ := (6*z^2 + 4*z^3)/28

def credit (z : ℂ) : ℂ := (13*z^2 + 8*z^3)/28

theorem norm_sq (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private theorem powers (z : ℂ) :
    (z^2).re = 2*z.re^2 - ‖z‖^2 ∧ (z^2).im = 2*z.re*z.im ∧
    (z^3).re = z.re*(4*z.re^2 - 3*‖z‖^2) ∧ (z^3).im = (4*z.re^2 - ‖z‖^2)*z.im := by
  rw [norm_sq]
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

private theorem evaluate {z D : ℂ} {t : ℝ} (hd : ‖D‖ = 1)
    (he : z = 1 - (t : ℂ)*D) :
    ‖z‖^2 = n t D.re ∧
    140 * ((1-D)*conj z).re + 140*(credit z).re - ‖z‖^2 = major t D.re ∧
    140 * (remainder z D + conj (correction z)).re = realPart t D.re ∧
    140 * (remainder z D + conj (correction z)).im = D.im * imagFactor t D.re := by
  have hh : D.re^2 + D.im^2 = 1 := by rw [← norm_sq, hd, one_pow]
  have hr : z.re = 1-t*D.re := by simp [he]
  have hi : z.im = -t*D.im := by simp [he]
  have hn : ‖z‖^2 = n t D.re := by
    rw [norm_sq, hr, hi]; unfold n
    linear_combination t^2 * hh
  have hx : ((1-D)*conj z).re = (1+t)*(1-D.re) := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.conj_re,
      Complex.sub_im, Complex.one_im, Complex.conj_im, hr, hi]
    linear_combination t * hh
  refine ⟨hn, ?_, ?_, ?_⟩
  all_goals
    obtain ⟨ha,hb,hc,hd'⟩ := powers z
    simp only [remainder, credit, correction, hx, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im, ha, hb, hc, hd', hn, hr, hi]
    norm_num
  · unfold major a b x; ring
  · unfold realPart a b x; ring
  · unfold imagFactor x; ring

/-- A pointwise estimate on the entire disk. It also covers z = 1 with D = 1. -/
theorem majorant {z D : ℂ} (hz : ‖z‖ ≤ 1) (hd : ‖D‖ = 1)
    (he : 1-z = (‖1-z‖ : ℂ)*D) (hc : 0 ≤ D.re) :
    ‖remainder z D + conj (correction z)‖ + ‖z‖^2/140 ≤
      ((1-D)*conj z).re + (credit z).re := by
  let t := ‖1-z‖
  have ht : 0 ≤ t := norm_nonneg _
  have ht' : t ≤ 2 := by unfold t; have h := norm_sub_le (1 : ℂ) z; rw [norm_one] at h; linarith
  obtain ⟨hn, hh, hr, hi⟩ := evaluate (z := z) (t := t) hd (by unfold t; rw [← he]; ring)
  have hc' : t/2 ≤ D.re := by
    have hu : n t D.re ≤ 1 := by rw [← hn]; nlinarith [norm_nonneg z]
    unfold n at hu
    rcases ht.eq_or_lt with h | h
    · linarith
    · by_contra! h'; nlinarith
  obtain ⟨hp, hg⟩ := signs ht ht' hc' ((Complex.re_le_norm D).trans_eq hd)
  have hy : D.im^2 = 1-D.re^2 := by
    have h : ‖D‖^2 = 1 := by rw [hd, one_pow]
    rw [norm_sq] at h
    linarith
  let w := remainder z D + conj (correction z)
  have hb : 140*‖w‖ ≤ major t D.re := by
    unfold w
    apply le_of_sq_le_sq _ hp
    rw [mul_pow, norm_sq, mul_add, ← mul_pow, ← mul_pow, hr, hi, mul_pow, hy]
    exact sub_nonneg.mp (show 0 ≤ major t D.re^2 -
      (realPart t D.re^2 + (1-D.re^2)*imagFactor t D.re^2) from by
        rw [← sub_sub]; exact hg)
  change 140*‖remainder z D + conj (correction z)‖ ≤ _ at hb
  linarith only [hb, hh]

end Cubic

end MathPapers.FiniteBandFourierOptimization
