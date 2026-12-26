module

public import OneSidedSmoothing.Projection

/-!
# A weighted polarization estimate for the projected iteration
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

theorem phase_polarize (z w : ℂ) :
    ‖1-z‖ * ‖phase z - phase w‖^2 / 2 =
      energy z - energy w - slope w (z-w) := by
  have he : ‖phase z - phase w‖^2 =
      2 - 2*(phase z * conj (phase w)).re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, phase_norm, phase_norm]
    ring
  have ha : ‖1-z‖ * (phase z * conj (phase w)).re = ((1-z) * conj (phase w)).re := by
    rw [← Complex.re_ofReal_mul, ← mul_assoc, ← phase_mul]
  rw [he]
  have hb := congrArg Complex.re (phase_norming w)
  rw [show ‖1-z‖ * (2-2*(phase z * conj (phase w)).re)/2 =
    ‖1-z‖- ‖1-z‖ * (phase z * conj (phase w)).re by ring, ha]
  simp only [slope, energy, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, Complex.one_re, Complex.one_im, Complex.ofReal_re] at *
  linarith

theorem phase_young (z w y g : ℂ) (he : (1-z)*g = y) :
    -2 * (slope w y - slope z y) ≤
    (slope w (w-z) - slope z (w-z)) + (500 * ‖y‖^2 + 1/500 * ‖g‖^2) := by
  have hh : -(slope w y - slope z y) ≤ ‖phase z - phase w‖ * ‖y‖ := by
    have hu := (neg_le_abs ((phase z-phase w)*conj y).re).trans (Complex.abs_re_le_norm _)
    rw [norm_mul,Complex.norm_conj] at hu
    rw [slope,slope,← Complex.sub_re,← sub_mul,
      show 1 - phase w - (1 - phase z) = phase z - phase w by ring]
    exact hu
  have hg : ‖y‖ = ‖1-z‖*‖g‖ := by rw [← he,norm_mul]
  have hy : 2 * (‖phase z-phase w‖ * ‖y‖) ≤
      ‖1-z‖ * ‖phase z-phase w‖^2/2 + 2*‖y‖*‖g‖ := by
    rw [hg]
    linarith [mul_nonneg (norm_nonneg (1-z)) (sq_nonneg (‖phase z-phase w‖ - 2*‖g‖))]
  rw [phase_polarize] at hy
  have ho : slope w (z-w) = -slope w (w-z) := by
    rw [show z-w = -(w-z) by ring, slope,map_neg,mul_neg,Complex.neg_re]; rfl
  linarith [slope_le z w, sq_nonneg (500*‖y‖-‖g‖)]

variable {p s v : ℝ → ℝ}

theorem Best.weighted_estimate (hp : Best p) (hs : Window s) (hv : Tangent v) :
    -2 * pairing s v ≤ pairing s (s-p) + 1000*squareMass v := by
  have hk := hs.difference hp.1
  have hg := hp.ratio_sq hv
  let F (r u : ℝ → ℝ) (t : ℝ) := slope (hat r t) (hat u t)
  have he {r u : ℝ → ℝ} (hr : Window r) (hu : Tangent u) :
      Integrable (F r u) := hr.slope_integrable hu.toBoth
  have hf (u : ℝ → ℝ) (hu : Tangent u) : (∫ t, F p u t) = 0 := by
    unfold F
    rw [hp.1.pair hu.toBoth hu.left, hp.orthogonal hu,mul_zero]
  have hi : Integrable (fun t ↦ F s v t - F p v t) := (he hs hv).sub (he hp.1 hv)
  have hj : Integrable (fun t ↦ F s (s-p) t - F p (s-p) t) := (he hs hk).sub (he hp.1 hk)
  have hx := hv.hat_two.norm.integrable_sq
  have hy := hg.1.norm.integrable_sq
  have hm : Integrable (fun t ↦ 500 * ‖hat v t‖^2 + 1/500 * ‖ratio p v t‖^2) :=
    (hx.const_mul _).add (hy.const_mul _)
  have hh := integral_mono (hi.const_mul (-2)) (hj.add hm) (fun t ↦ by
    change -2 * (F s v t - F p v t) ≤ F s (s-p) t - F p (s-p) t +
      (500 * ‖hat v t‖^2 + 1/500 * ‖ratio p v t‖^2)
    unfold F
    rw [hat_sub hs.l1 hp.1.l1]
    exact phase_young _ _ _ _ (hp.ratio_mul hv t))
  have hs' (u : ℝ → ℝ) (hu : Tangent u) : (∫ t, F s u t) = 2*π * pairing s u :=
    hs.pairing_fourier hu
  simp only [Pi.add_apply, integral_add hj hm, integral_const_mul,
    integral_sub (he hs hv) (he hp.1 hv), integral_sub (he hs hk) (he hp.1 hk),
    integral_add (hx.const_mul _) (hy.const_mul _), hf _ hv, hf _ hk, hs' _ hv,
    hs' _ hk, hv.plancherel] at hh
  have ha := mul_le_mul_of_nonneg_right pi_gt_three.le (squareMass_nonneg v)
  have hb := hg.2
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*π)
  have hn := squareMass_nonneg v
  unfold squareMass at *
  linarith

end MathPapers.OneSidedSmoothing
