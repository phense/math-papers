module

public import OneSidedSmoothing.Cancellation

/-!
# A lower frame bound for the component perpendicular to the phase
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

/-- The signed distance from a real line in the Fourier plane. -/
def transverse (z v : ℂ) : ℝ := (conj (phase z)*v).im

theorem transverse_bound (z v : ℂ) : |transverse z v| ≤ ‖v‖ := by
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, phase_norm, one_mul]

theorem transverse_conj (z v : ℂ) : transverse (conj z) (conj v) = -transverse z v := by
  simp only [transverse,phase_conj,← map_mul,Complex.conj_im]

/-- The mixed term here disappears only after integration. -/
theorem transverse_estimate {z v g : ℂ} (hz : ‖z‖ ≤ 1) (hg : (1-z)*g = v) :
    ‖v‖^2 ≤ 2*(v*g).re + 1/1000000 * ‖g‖^2 + 4000000 * (transverse z v)^2 := by
  have ha : ‖1-z‖^2 ≤ 2*(1-z).re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_eq_norm_sq,
      one_mul, Complex.conj_re, Complex.sub_re, Complex.one_re]
    nlinarith [norm_nonneg z]
  have hb : ‖v‖^2 ≤ 2*(v*conj g).re := by
    rw [← hg, norm_mul, mul_pow, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)
  have hc : transverse z v = ‖1-z‖ * g.im := by
    rw [transverse, ← hg, ← mul_assoc, mul_comm (conj _) _, phase_norming,
      Complex.im_ofReal_mul]
  have hd : v.im * g.im ≤ ‖g‖ * |transverse z v| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hc, abs_mul, abs_of_nonneg (norm_nonneg _)]
    refine (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm v) (abs_nonneg g.im)).trans ?_
    rw [← hg, norm_mul, mul_comm ‖1-z‖, mul_assoc]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hb ⊢
  nlinarith only [hb,hd,sq_abs (transverse z v),
    sq_nonneg (‖g‖-2000000*|transverse z v|)]

variable {p v : ℝ → ℝ}

theorem Both.transverse_integrable (hp : Both p) (hv : Both v) :
    Integrable (fun t ↦ transverse (hat p t) (hat v t) ^ 2) := by
  have hc := continuous_hat hp.l1
  have hd := continuous_hat hv.l1
  refine hv.hat_two.norm.integrable_sq.mono'
    (by apply Measurable.aestronglyMeasurable; unfold transverse; fun_prop)
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.mpr ((transverse_bound _ _).trans (le_abs_self _))

theorem Best.transverse_lower (hp : Best p) (hv : Tangent v) :
    squareMass v ≤ 1000000 * ∫ t, transverse (hat p t) (hat v t) ^ 2 := by
  obtain ⟨hg, hb⟩ := hp.ratio_sq hv
  have hi : Integrable (fun t ↦ (hat v t * ratio p v t).re) :=
    (show Integrable (fun t ↦ hat v t * ratio p v t) from hv.hat_two.integrable_mul hg).re
  have hj := hg.norm.integrable_sq
  have hk := hp.1.transverse_integrable hv.toBoth
  have hs : Integrable (fun t ↦ 2*(hat v t * ratio p v t).re +
      1/1000000 * ‖ratio p v t‖^2) := (hi.const_mul 2).add (hj.const_mul _)
  have hh := integral_mono hv.hat_two.norm.integrable_sq
    (hs.add (hk.const_mul 4000000))
    (fun t ↦ transverse_estimate (hp.1.hat_le t) (hp.ratio_mul hv t))
  simp only [Pi.add_apply, integral_add (hi.const_mul _) (hj.const_mul _),
    integral_add hs (hk.const_mul _),
    integral_const_mul, hp.ratio_cancel hv, hv.plancherel] at hh
  have hh' := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (squareMass_nonneg v)
  unfold squareMass at *
  linarith [integral_nonneg (μ := volume)
    (fun t ↦ sq_nonneg (transverse (hat p t) (hat v t)))]

end MathPapers.OneSidedSmoothing
