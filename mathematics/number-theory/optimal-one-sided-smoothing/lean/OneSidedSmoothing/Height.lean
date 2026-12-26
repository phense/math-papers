module

public import OneSidedSmoothing.Trace

/-!
# The exact right-hand height of the mean-one optimizer
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

variable {p : ℝ → ℝ}

theorem Window.survival_slope (hp : Window p) {t : ℝ} (ht : t ≠ 0) :
    slope (hat p t) (hat (smooth p) t) = (hat (smooth p) t).re := by
  have hh := hp.transform t
  rw [hp.smooth_window.char] at hh
  have hu : (conj (phase (hat p t))*hat (smooth p) t).re = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hp.first_pos.ne' ht)
    rw [mul_zero,← Complex.re_ofReal_mul,mul_left_comm,hh,mul_left_comm, mul_comm (conj _) _,
      phase_norming]
    simp
  simp only [slope,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.one_re,
    Complex.one_im,Complex.conj_re,Complex.conj_im] at *
  linarith

/-- A trace identity for every density on the unit interval. -/
theorem Window.height_identity (hp : Window p) :
    (∫ t, slope (hat p t) (hat (smooth p) t)) = π * (1/first p) := by
  have he : (fun t ↦ slope (hat p t) (hat (smooth p) t)) =ᵐ[volume]
      (fun t ↦ (hat (smooth p) t).re) :=
    ae_ne_zero.mono fun _ ht ↦ hp.survival_slope ht
  have hi := (hp.slope_integrable hp.smooth_window.toBoth).congr he
  rw [integral_congr_ae he,
    fourier_trace hp.smooth_window.l1 hi hp.even_continuous.continuousAt hp.even_eq]
  simp [evenSmooth]

theorem Best.level_first (hp : Best p) : 2*level p*first p = 1 := by
  have he := hp.level_test hp.1.smooth_window
  rw [hp.1.height_identity] at he
  exact ((div_eq_iff hp.1.first_pos.ne').mp
    (show 1/first p = 2*level p from by field_simp at he; exact he)).symm

theorem Best.height (hp : Best p) :
    first (smooth p) / first p = 2/π := by
  rw [div_eq_div_iff hp.1.first_pos.ne' pi_pos.ne']
  linarith [congrArg (fun z ↦ z * (π * first (smooth p))) hp.level_first,
    congrArg (fun z ↦ z * (2 * first p)) hp.level_identity]

end MathPapers.OneSidedSmoothing
