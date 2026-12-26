module

public import OneSidedSmoothing.Tangent
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A one-sided quotient estimate

The inverse of (1-P) is never treated as an integrable convolution kernel.
We iterate an averaging equation on the unused half-line instead.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

/-- Division at t = 0 uses Lean's total inverse. -/
def ratio (p v : ℝ → ℝ) (t : ℝ) := hat v t / (1-hat p t)

variable {p v : ℝ → ℝ}

theorem Best.ratio_sq (hp : Best p) (hv : Tangent v) :
    MemLp (ratio p v) 2 ∧
    (∫ t, ‖ratio p v t‖^2) ≤ 1000000 * squareMass v := by
  let I := Icc (-2 : ℝ) 2
  let f := I.indicator (fun _ ↦ squareMass v)
  have hi : Integrable f :=
    (integrableOn_const (C := squareMass v) (s := I)
      (by unfold I; rw [Real.volume_Icc]; finiteness)).integrable_indicator measurableSet_Icc
  have hh (t : ℝ) : ‖ratio p v t‖^2 ≤ 176400 * f t + 19600 * ‖hat v t‖^2 := by
    have hn := squareMass_nonneg v
    rw [ratio, norm_div]
    by_cases h : t ∈ I
    · have hsmall : |t| ≤ 2 := abs_le.mpr h
      rw [show f t = squareMass v from indicator_of_mem h _]
      by_cases ht : t = 0
      · simp only [ht, hat_zero, hv.zero, Complex.ofReal_zero, norm_zero, zero_div]
        norm_num
        positivity
      have hb := hp.chord_small hsmall
      have hd : 0 < ‖1-hat p t‖ := by linarith [abs_pos.mpr ht]
      have he : ‖hat v t‖ / ‖1-hat p t‖ ≤ 420 * ∫ x, |v x| := by
        rw [div_le_iff₀ hd]
        have hl : 0 ≤ ∫ x, |v x| := integral_nonneg (fun _ ↦ abs_nonneg _)
        nlinarith [hv.chord t, mul_le_mul_of_nonneg_right hb hl]
      have hs := pow_le_pow_left₀ (by positivity) he 2
      nlinarith [hv.mass_le, sq_nonneg ‖hat v t‖]
    · have hb := hp.chord_large ((lt_of_not_ge (mt abs_le.mp h)).le)
      have hd : 0 < ‖1-hat p t‖ := by linarith
      have he : ‖hat v t‖ / ‖1-hat p t‖ ≤ 140 * ‖hat v t‖ := by
        rw [div_le_iff₀ hd]
        nlinarith [mul_le_mul_of_nonneg_right hb (norm_nonneg (hat v t))]
      rw [show f t = 0 from indicator_of_notMem h _]
      nlinarith [pow_le_pow_left₀ (by positivity) he 2]
  have hm := continuous_hat hv.l1
  have hc := continuous_hat hp.1.l1
  have hmeas : Measurable (ratio p v) := hm.measurable.div (measurable_const.sub hc.measurable)
  have hb : Integrable (fun t ↦ 176400 * f t + 19600 * ‖hat v t‖^2) :=
    (hi.const_mul _).add (hv.hat_two.norm.integrable_sq.const_mul _)
  have hs : Integrable (fun t ↦ ‖ratio p v t‖^2) := by
    refine hb.mono' (hmeas.norm.pow_const _).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hh t
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr hs, ?_⟩
  apply (integral_mono hs hb hh).trans
  rw [integral_add (hi.const_mul _) (hv.hat_two.norm.integrable_sq.const_mul _),
    integral_const_mul, integral_const_mul, hv.plancherel]
  unfold f I
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc, smul_eq_mul]
  norm_num
  have h := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (squareMass_nonneg v)
  have hn := squareMass_nonneg v
  unfold squareMass at *
  linarith

theorem Best.hat_strict (hp : Best p) {t : ℝ} (ht : t ≠ 0) : ‖hat p t‖ < 1 := by
  have := hp.1.prob
  apply lt_of_le_of_ne (hp.1.hat_le t)
  intro h
  let z := hat p t
  let f (x : ℝ) := wave t x * conj z
  have hn (x : ℝ) : ‖f x‖ = 1 := by simp [f,z,h]
  have hc : Continuous f := by unfold f wave; fun_prop
  have hi : Integrable f (law p) :=
    Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ (hn x).le)
  have he : (∫ x, f x ∂law p) = 1 := by
    have hh : (∫ x, wave t x ∂law p) = z :=
      (charFun_apply_real t).symm.trans (congrFun hp.1.char t)
    unfold f
    rw [integral_mul_const, hh, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      show ‖z‖ = 1 from h, one_pow, Complex.ofReal_one]
  have hr : (fun x ↦ (f x).re) =ᵐ[law p] fun _ ↦ 1 := by
    have hr : Integrable (fun x ↦ (f x).re) (law p) := hi.re
    have hh : (∫ x, 1 - (f x).re ∂law p) = 0 := by
      rw [integral_sub (integrable_const _) hr,
        show (∫ x, (f x).re ∂law p) = (∫ x, f x ∂law p).re from integral_re hi, he]
      simp
    have hh' := (integral_eq_zero_iff_of_nonneg (f := fun x ↦ 1 - (f x).re)
      (fun x ↦ sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (hn x)))
      ((integrable_const _).sub hr)).mp hh
    exact hh'.mono fun _ hx ↦ (sub_eq_zero.mp hx).symm
  have hae : (fun x ↦ (f x).re) =ᵐ[volume.restrict (Ioo 0 1)] fun _ ↦ (1 : ℝ) := by
    rw [EventuallyEq, law, ae_withDensity_iff' hp.1.l1.aemeasurable.ennreal_ofReal] at hr
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hr, hp.positive] with x hx hx' hy
    exact hx (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le (by norm_num) (hx' hy))).ne'
  have hc' := Complex.continuous_re.comp hc
  have hcl := (Measure.eqOn_of_ae_eq hae hc'.continuousOn continuousOn_const (by
    rw [isOpen_Ioo.interior_eq]; exact subset_closure)).closure hc' continuous_const
  rw [closure_Ioo zero_ne_one] at hcl
  have hz : z.re = 1 := by simpa [f] using hcl (left_mem_Icc.mpr zero_le_one)
  have hm : z.im = 0 := by
    have hu := Complex.sq_norm_sub_sq_re z
    rw [hz, show ‖z‖ = 1 from h, sub_self] at hu
    exact sq_eq_zero_iff.mp hu.symm
  exact hp.1.hat_ne_one ht (Complex.ext hz hm)

end MathPapers.OneSidedSmoothing
