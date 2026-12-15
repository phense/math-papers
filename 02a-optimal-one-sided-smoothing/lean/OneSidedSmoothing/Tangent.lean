module

public import OneSidedSmoothing.Solution

/-!
# Frequency bounds for a contact density and a mean-zero perturbation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

/-- The excluded direction is change of total mass. -/
structure Tangent (v : ℝ → ℝ) : Prop extends Both v where
  off : ∀ x, x ∉ Ioo (0 : ℝ) 1 → v x = 0
  zero : (∫ x, v x) = 0

def squareMass (v : ℝ → ℝ) : ℝ := ∫ x, v x^2

theorem squareMass_nonneg (v : ℝ → ℝ) : 0 ≤ squareMass v :=
  integral_nonneg (fun _ ↦ sq_nonneg _)

variable {p q v : ℝ → ℝ}

theorem Window.difference (hq : Window q) (hp : Window p) : Tangent (q-p) := by
  refine ⟨hq.toBoth.sub hp.toBoth, fun x hx ↦ ?_, ?_⟩
  · simp [hq.off x hx, hp.off x hx]
  · simp only [Pi.sub_apply, integral_sub hq.l1 hp.l1, hq.mass, hp.mass, sub_self]

theorem Both.mass_of_support (hv : Both v) (ho : ∀ x, x ∉ Ioo (0 : ℝ) 1 → v x = 0) :
    (∫ x, |v x|)^2 ≤ squareMass v := by
  let L := ∫ x, |v x|
  have hh : ∀ x, 2*L*|v x| ≤ v x^2 + L^2*flat x := by
    intro x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [flat, indicator_of_mem hx]
      nlinarith [sq_nonneg (|v x|-L), sq_abs (v x)]
    · simp [ho x hx, flat, hx]
  have hi := integral_mono (hv.l1.abs.const_mul (2*L))
    (hv.l2.integrable_sq.add (flat_window.l1.const_mul (L^2))) hh
  simp only [Pi.add_apply, integral_const_mul, integral_add hv.l2.integrable_sq
    (flat_window.l1.const_mul (L^2)), flat_window.mass] at hi
  change 2*L*L ≤ squareMass v + L^2*1 at hi
  change L^2 ≤ squareMass v
  linarith

theorem Tangent.mass_le (hv : Tangent v) :
    (∫ x, |v x|)^2 ≤ squareMass v := hv.mass_of_support hv.off

theorem Tangent.chord (hv : Tangent v) (t : ℝ) : ‖hat v t‖ ≤ |t| * ∫ x, |v x| := by
  have hh : (∫ x, (v x : ℂ)) = 0 := by
    exact (integral_ofReal (𝕜 := ℂ)).trans (by rw [hv.zero]; rfl)
  have he : hat v t = ∫ x, wave t x * (v x : ℂ) - v x := by
    have hi : Integrable (fun x ↦ (v x : ℂ)) := hv.l1.ofReal
    rw [integral_sub (integrable_wave_mul hi t) hi, hh, sub_zero, hat]
  rw [he, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono ((integrable_wave_mul hv.l1.ofReal t).sub hv.l1.ofReal).norm
      (hv.l1.abs.const_mul _) (fun x ↦ ?_))
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · change ‖wave t x * (v x : ℂ) - v x‖ ≤ _
    rw [← sub_one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [wave, mul_comm _ Complex.I, ← Complex.ofReal_mul]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hx.2.le
  · simp [hv.off x hx]

theorem first_flat : first flat = 1/2 := by
  have hh : (fun x ↦ x * flat x) = (Ioo (0 : ℝ) 1).indicator (fun x ↦ x) := by
    funext x; simp [Set.indicator, flat]
  rw [first, hh, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

theorem Window.moment_integrable (hp : Window p) : Integrable (fun x ↦ x * p x) := by
  refine hp.l1.mono' (measurable_id.aestronglyMeasurable.mul hp.l1.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx.1, abs_of_nonneg (hp.nn x)]
    exact mul_le_of_le_one_left (hp.nn x) hx.2.le
  · simp [hp.off x hx]

theorem Best.first_lower (hp : Best p) : 1/140 ≤ first p := by
  have he : ∀ᵐ x, (1/70 : ℝ) * (x * flat x) ≤ x * p x := by
    filter_upwards [hp.positive] with x hx
    by_cases hi : x ∈ Ioo (0 : ℝ) 1
    · rw [flat, indicator_of_mem hi, mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_left (hx hi) hi.1.le
    · simp [flat, hi, hp.1.off x hi]
  have hh := integral_mono_ae (flat_window.moment_integrable.const_mul (1/70))
    hp.1.moment_integrable he
  rw [integral_const_mul] at hh
  change 1/70 * first flat ≤ first p at hh
  rw [first_flat] at hh
  linarith

private theorem wave_im (t x : ℝ) :
    (wave t x * (p x : ℂ)).im = sin (t*x)*p x := by
  rw [wave, ← Complex.ofReal_mul, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.exp_ofReal_mul_I_im]
  ring

theorem Best.chord_pos (hp : Best p) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2) :
    t/420 ≤ ‖1-hat p t‖ := by
  have hh : t/3 * first p ≤ (hat p t).im := by
    have hi := integrable_wave_mul hp.1.l1.ofReal t
    rw [hat, show (∫ x, wave t x * (p x : ℂ)).im = ∫ x, (wave t x * (p x : ℂ)).im
      from (integral_im hi).symm, first, ← integral_const_mul]
    refine integral_mono (hp.1.moment_integrable.const_mul _) hi.im (fun x ↦ ?_)
    change t/3 * (x*p x) ≤ (wave t x * (p x : ℂ)).im
    rw [wave_im, ← mul_assoc, div_mul_eq_mul_div]
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · have h0 := mul_nonneg ht hx.1.le
      have h2 := (mul_le_of_le_one_right ht hx.2.le).trans ht'
      have hs : (t*x)^2 ≤ 4 := by nlinarith
      apply mul_le_mul_of_nonneg_right _ (hp.1.nn _)
      nlinarith [Real.sin_ge_sub_cube h0, mul_le_mul_of_nonneg_right hs h0]
    · simp [hp.1.off x hx]
  have hi := Complex.abs_im_le_norm (1-hat p t)
  rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at hi
  nlinarith [le_abs_self (hat p t).im, mul_le_mul_of_nonneg_left hp.first_lower ht]

theorem Best.chord_small (hp : Best p) {t : ℝ} (ht : |t| ≤ 2) :
    |t|/420 ≤ ‖1-hat p t‖ := by
  have hh := hp.chord_pos (abs_nonneg t) ht
  rcases le_total 0 t with hx | hx
  · simpa only [abs_of_nonneg hx] using hh
  · rw [abs_of_nonpos hx, hat_neg] at hh
    rw [abs_of_nonpos hx]
    have he := Complex.norm_conj (1-hat p t)
    rw [map_sub, map_one] at he
    rwa [he] at hh

private theorem wave_re (t x : ℝ) :
    (wave t x * (p x : ℂ)).re = cos (t*x)*p x := by
  rw [Complex.re_mul_ofReal, wave, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem hat_flat_re {t : ℝ} (ht : t ≠ 0) : (hat flat t).re = sin t / t := by
  have hi := integrable_wave_mul flat_window.l1.ofReal t
  have he : (fun x ↦ cos (t*x)*flat x) = (Ioo (0 : ℝ) 1).indicator (fun x ↦ cos (t*x)) := by
    funext x; simp [Set.indicator, flat]
  rw [hat, show (∫ x, wave t x * (flat x : ℂ)).re = ∫ x, (wave t x * (flat x : ℂ)).re
    from (integral_re hi).symm]
  simp only [wave_re, he, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_mul_left cos ht,
    mul_zero, mul_one, integral_cos, sin_zero, sub_zero, smul_eq_mul, div_eq_inv_mul]

theorem Best.chord_large (hp : Best p) {t : ℝ} (ht : 2 ≤ |t|) :
    1/140 ≤ ‖1-hat p t‖ := by
  have ht' : 0 < |t| := by linarith
  have hh : (hat flat t).re ≤ 1/2 := by
    rw [hat_flat_re (abs_pos.mp ht')]
    refine (le_abs_self _).trans ?_
    rw [abs_div, div_le_iff₀ ht']
    linarith [Real.abs_sin_le_one t]
  have hw (v : ℝ → ℝ) (hv : Window v) :
      Integrable (fun x ↦ v x - (wave t x * (v x : ℂ)).re) ∧
      (∫ x, v x - (wave t x * (v x : ℂ)).re) = 1 - (hat v t).re := by
    have hi : Integrable (fun x ↦ wave t x * (v x : ℂ)) := integrable_wave_mul hv.l1.ofReal t
    have hr : Integrable (fun x ↦ (wave t x * (v x : ℂ)).re) := hi.re
    refine ⟨hv.l1.sub hr, ?_⟩
    rw [integral_sub hv.l1 hr, hv.mass]
    exact congrArg (fun y ↦ 1-y) (integral_re hi)
  have he : (1/70 : ℝ) * (1-(hat flat t).re) ≤ 1 - (hat p t).re := by
    rw [← (hw flat flat_window).2, ← (hw p hp.1).2, ← integral_const_mul]
    refine integral_mono_ae ((hw flat flat_window).1.const_mul _) (hw p hp.1).1 ?_
    filter_upwards [hp.positive] with x hx
    rw [wave_re, wave_re]
    by_cases h : x ∈ Ioo (0 : ℝ) 1
    · rw [flat, indicator_of_mem h, mul_one]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hx h)) (sub_nonneg.mpr (cos_le_one (t*x)))]
    · simp [hp.1.off x h, flat, h]
  have hx := Complex.re_le_norm (1-hat p t)
  rw [Complex.sub_re, Complex.one_re] at hx
  linarith

end MathPapers.OneSidedSmoothing
