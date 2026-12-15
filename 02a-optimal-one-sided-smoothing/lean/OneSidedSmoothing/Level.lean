module

public import OneSidedSmoothing.Exterior

/-!
# The value at the left endpoint and bounds on the contact level
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

variable {p q : ℝ → ℝ}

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

/-- The continuous representative at the initial endpoint is twice the
action in the normalized Fourier convention. -/
theorem Best.profile_left (h : Best p) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x ≥ 0, 1/70 ≤ g x) ∧
      p =ᵐ[volume] (Ioo (0 : ℝ) 1).indicator g ∧ π * g 0 = action p ∧ g 0 ≤ 1 := by
  refine ⟨fun x ↦ 2*(level p - rest p x), ?_, fun x hx ↦ ?_, ?_, ?_, ?_⟩
  · exact continuous_const.mul (continuous_const.sub h.1.rest_continuous)
  · linarith [h.1.margin hx]
  · exact h.canonical
  · linarith [h.1.left_value]
  · apply le_of_mul_le_mul_left _ pi_pos
    linarith [h.1.left_value, h.level_bound,
      mul_nonneg pi_pos.le (sq_nonneg (level p-1))]

end MathPapers.OneSidedSmoothing
