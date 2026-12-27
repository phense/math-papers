-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing (Tangent, Exterior, Level, Quadratic). See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Minimum
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Quantitative bounds for the auxiliary density and its mean
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

def squareMass (v : ℝ → ℝ) : ℝ := ∫ x, v x^2

theorem squareMass_nonneg (v : ℝ → ℝ) : 0 ≤ squareMass v :=
  integral_nonneg (fun _ ↦ sq_nonneg _)

variable {p q v : ℝ → ℝ}

theorem Window.moment_integrable (hp : Window p) : Integrable (fun x ↦ x * p x) := by
  refine hp.l1.mono' (measurable_id.aestronglyMeasurable.mul hp.l1.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx.1, abs_of_nonneg (hp.nn x)]
    exact mul_le_of_le_one_left (hp.nn x) hx.2.le
  · simp [hp.off x hx]

theorem Window.first_le (hp : Window p) : first p ≤ 1 := by
  refine (integral_mono hp.moment_integrable hp.l1 fun x ↦ ?_).trans_eq hp.mass
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · exact mul_le_of_le_one_left (hp.nn x) hx.2.le
  · simp [hp.off x hx]

/-- The Lagrange multiplier of the mean constraint is fixed by scaling. -/
theorem Best.level_identity (h : Best p) : π * level p * first (smooth p) = 1 := by
  let c := π * level p * first (smooth p)
  have he : IsLocalMin (fun s : ℝ ↦ c*(s-1)-log s) 1 := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hs
    have hs' : 0 < s := hs
    have hm := h.1.smooth_window
    have hn := hm.at_first.dilate hs'
    obtain ⟨fn,hJ⟩ := finiteCost_dilate_and_value hs' hm.finite
    obtain ⟨v,hv⟩ := variation_exists hn hm.at_first fn hm.finite
    have hg := h.free_dual hv hn fn
    have hd : 0 ≤ ∫ t in Ioi 0, defect p (dilate s (law (smooth p))) t :=
      setIntegral_nonneg measurableSet_Ioi (fun _ ht ↦ defect_nonneg p _ ht)
    have ht : 0 ≤ outsideMass v :=
      integral_nonneg_of_ae ((hv.exterior_bounds h.1).mono fun _ hx ↦ hx.1)
    rw [hJ] at hg
    dsimp only [c]
    rw [log_one]
    linarith [mul_nonneg pi_pos.le ht]
  have hder := (((hasDerivAt_id' (1 : ℝ)).sub_const 1).const_mul c).sub
    (hasDerivAt_log one_ne_zero)
  have hzero := he.hasDerivAt_eq_zero hder
  simpa only [c, mul_one, inv_one, sub_eq_zero] using hzero

theorem slope_diagonal (z : ℂ) :
    slope z z = energy z + (Cubic.remainder z (phase z)).re := by
  have he := congrArg Complex.re (phase_norming z)
  simp only [slope, energy, Cubic.remainder, Complex.div_ofNat_re, Complex.mul_re,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re] at *
  linarith

theorem Window.left_value (hp : Window p) :
    2*π * (level p - rest p 0) = action p := by
  have he : Integrable (fun t ↦ (errorTerm p t).re) := hp.error_integrable.re
  have hh := hp.level_eq
  simp only [slope_diagonal] at hh
  change (∫ t, energy (hat p t) + (errorTerm p t).re) = _ at hh
  rw [integral_add hp.energy_integrable he] at hh
  rw [mul_sub,rest,back_zero hp.error_integrable,action]
  linarith

theorem slope_quadratic (z w : ℂ) (c : ℝ) :
    2*c*slope z w ≤ 2*(slope z z - energy z) + c^2 * ‖w‖^2 := by
  have he := sq_nonneg ‖1-phase z - (c : ℂ)*w‖
  have hn := Cubic.norm_sq (phase z)
  rw [phase_norm, one_pow] at hn
  rw [slope_diagonal, add_sub_cancel_left]
  simp only [slope, Cubic.remainder, Cubic.norm_sq, Complex.div_ofNat_re,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
    Complex.ofReal_im] at he ⊢
  linarith

theorem Best.level_test (hp : Best p) (hq : Window q) :
    (∫ t, slope (hat p t) (hat q t)) = 2*π * level p := by
  have he : (fun x ↦ potential p x * q x) =ᵐ[volume] (fun x ↦ level p * q x) := by
    filter_upwards [hp.contact] with x hx
    by_cases h : x ∈ Ioo (0 : ℝ) 1
    · rw [hx h]
    · simp [hq.off x h]
  rw [hp.1.pair hq.toBoth (fun x hx ↦ hq.off x (fun hr ↦ hx.not_gt hr.1)),
    integral_congr_ae he, integral_const_mul, hq.mass, mul_one]

theorem flat_sq : squareMass flat = 1 := by
  have he (x : ℝ) : flat x^2 = flat x := by simp [flat,Set.indicator]
  simp only [squareMass,he,flat_window.mass]

/-- Test the full multiplier against the transform of h times the unit box. -/
theorem Best.level_bound (hp : Best p) :
    2*π * (level p - 1)^2 + 2 * action p ≤ 2*π := by
  have hs := hp.1.slope_integrable hp.1.toBoth
  have he := hp.1.energy_integrable
  have ht := hp.1.slope_integrable flat_window.toBoth
  have hf := flat_window.hat_two.norm.integrable_sq
  have hh := integral_mono (ht.const_mul (2*level p))
    (((hs.sub he).const_mul 2).add (hf.const_mul (level p^2)))
    (fun t ↦ slope_quadratic _ _ _)
  have hd : Integrable (fun t ↦ slope (hat p t) (hat p t) - energy (hat p t)) := hs.sub he
  have hu : (∫ t, flat t ^ 2) = 1 := flat_sq
  simp only [Pi.add_apply, Pi.sub_apply, integral_add (hd.const_mul _) (hf.const_mul _),
    integral_const_mul, integral_sub hs he, hp.level_test flat_window, hp.1.level_eq,
    flat_window.plancherel,hu] at hh
  unfold action
  linarith

theorem Best.norm_bound (hp : Best p) : squareMass p ≤ 4 := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*π)
  unfold squareMass
  linarith [hp.1.coercive,hp.level_bound,
    mul_nonneg pi_pos.le (sq_nonneg (level p-1))]

theorem Best.mean_lower (hp : Best p) : 1/8 ≤ first (smooth p) := by
  have ha : 0 ≤ action p := integral_nonneg (fun _ ↦ energy_nonneg _)
  have hh : (level p - 1)^2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*π)
    linarith [hp.level_bound]
  have hl : level p ≤ 2 := by nlinarith
  have hk : π * level p ≤ 8 := by linarith [mul_le_mul_of_nonneg_left hl pi_pos.le,pi_lt_four]
  linarith [hp.level_identity,
    mul_le_mul_of_nonneg_right hk hp.1.smooth_window.first_pos.le]

end MathPapers.FiniteBandFourierOptimization
