module

public import OneSidedSmoothing.LogComparison
public import OneSidedSmoothing.RadialLog
public import OneSidedSmoothing.Smoothing
public import OneSidedSmoothing.Fatou
public import OneSidedSmoothing.DiskKernel

/-!
# A positive radial comparison for survival densities
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace LogModulus

def width (p : ℝ → ℝ) (r : ℝ) := r * first p + (1-r) * first (smooth p)

def reference (p : ℝ → ℝ) (r t : ℝ) := (1-r)^2 + (width p r*t)^2

def compensated (p : ℝ → ℝ) (r t : ℝ) :=
  (log (reference p r t) / 2 - log ‖1-(r:ℂ)*hat p t‖) / t^2

def logLoss (μ : Measure ℝ) (t : ℝ) := -log ‖charFun μ t‖ / t^2

variable {p : ℝ → ℝ} {r t : ℝ}

theorem width_pos (hp : Window p) (hr : r ∈ Ioo (0:ℝ) 1) : 0 < width p r :=
  add_pos (mul_pos hr.1 hp.first_pos) (mul_pos (sub_pos.mpr hr.2) hp.smooth_window.first_pos)

theorem radial_pos (hp : Window p) (hr : r ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    0 < ‖1-(r:ℂ)*hat p t‖ := by
  have hh := norm_sub_norm_le (1:ℂ) ((r:ℂ)*hat p t)
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1] at hh
  linarith [hr.2,mul_le_of_le_one_right hr.1.le (hp.hat_le t)]

theorem radial_norm (hp : Window p) (r t : ℝ) :
    ‖1-(r:ℂ)*hat p t‖^2 = (1-r)^2 + (r*first p*t)^2 * ‖charFun (law (smooth p)) t‖^2 +
      2*(1-r)*(r*first p*t) * (charFun (law (smooth p)) t).im := by
  have he : 1-(r:ℂ)*hat p t = (↑(1-r):ℂ) -
      ↑(r*first p*t) * charFun (law (smooth p)) t * Complex.I := by
    rw [mul_assoc r,Complex.ofReal_mul,mul_assoc (r:ℂ),hp.transform]
    push_cast
    linear_combination (r:ℂ)*(1-hat p t)*Complex.I_sq
  rw [he]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  ring

theorem radial_le (hp : Window p) (hr : r ∈ Ioo (0:ℝ) 1) (ht : 0 < t) :
    ‖1-(r:ℂ)*hat p t‖^2 ≤ reference p r t := by
  have := hp.smooth_window.prob
  have hz := hp.smooth_window.at_first.chord t
  have hh := (Complex.im_le_norm (charFun (law (smooth p)) t - 1)).trans hz
  rw [Complex.sub_im,Complex.one_im,sub_zero,abs_of_pos ht] at hh
  have hu := pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le_one (μ := law (smooth p)) t) 2
  rw [radial_norm hp,reference,width]
  have hw : 0 < 2*(1-r)*(r*first p*t) := by
    have := hp.first_pos
    have := sub_pos.mpr hr.2
    have := hr.1
    positivity
  linarith only [mul_le_mul_of_nonneg_left hh hw.le,
    mul_le_mul_of_nonneg_left hu (sq_nonneg (r*first p*t)),sq_nonneg ((1-r)*first (smooth p)*t)]

theorem compensated_nonneg (hp : Window p) (hr : r ∈ Ioo (0:ℝ) 1) (ht : 0 < t) :
    0 ≤ compensated p r t := by
  have hh := log_le_log (pow_pos (radial_pos hp hr t) 2) (radial_le hp hr ht)
  rw [log_pow] at hh
  push_cast at hh
  exact div_nonneg (by linarith) (sq_nonneg _)

theorem compensated_identity (hp : Window p) (hr : r ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    compensated p r t =
      quadraticLog (width p r/(1-r)) t - radialCost (law p) r t := by
  have hb := sub_pos.mpr hr.2
  have he : reference p r t = (1-r)^2 * (1+(width p r/(1-r)*t)^2) := by
    unfold reference
    field_simp
  rw [compensated,he,log_mul (by positivity) (by positivity),log_pow,quadraticLog,
    radialCost,radial,hp.char]
  push_cast
  ring

theorem compensated_integral (hp : Window p) (hr : r ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (compensated p r) (Ioi 0) ∧
    (∫ t in Ioi 0, compensated p r t) = first (smooth p) * (π/2) := by
  have hb := sub_pos.mpr hr.2
  obtain ⟨hi,he⟩ := quadratic_integral (div_pos (width_pos hp hr) hb)
  have hj := radial_integral hp.at_first hr
  have hk : IntegrableOn (radialCost (law p) r) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [hj]
    have := hp.first_pos
    have := hr.1
    positivity
  rw [funext (compensated_identity hp hr)]
  refine ⟨hi.sub hk,?_⟩
  rw [integral_sub hi hk,he,hj,width]
  field_simp
  ring

end LogModulus

end MathPapers.OneSidedSmoothing
