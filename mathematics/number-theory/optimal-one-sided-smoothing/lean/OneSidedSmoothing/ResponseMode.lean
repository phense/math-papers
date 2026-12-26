module

public import OneSidedSmoothing.ResponseSample

/-!
# An exact second variation at each frequency
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {p v : ℝ → ℝ} {ν : Measure ℝ} {L t : ℝ}

/-- The Fourier relation for a rescaled survival difference, needed only
at the frequency being tested. -/
def Mode (p : ℝ → ℝ) (ν : Measure ℝ) (L : ℝ) (v : ℝ → ℝ) (t : ℝ) :=
  (L:ℂ) * (paired p ν t - (radius p t:ℂ)) =
    (t:ℂ) * (conj (phase (hat p t)) * hat v t)

def bend (p : ℝ → ℝ) (ν : Measure ℝ) (L t : ℝ) := L^2 * defect p ν t

theorem Sample.mode (s : Sample p) (hp : Window p) (ht : 0 < t) :
    Mode p s.ν s.L s.signal t := by
  rw [Mode,s.varies.paired_eq hp ht,s.transform,radius]
  ring

theorem Mode.of_difference (hp : Window p) (ht : 0 < t)
    (h : (L:ℂ) * (charFun ν t - charFun (law (smooth p)) t) =
      (t:ℂ)*Complex.I*hat v t) : Mode p ν L v t := by
  rw [Mode,radius,← hp.norming ht,paired,← mul_sub,mul_left_comm,h]
  linear_combination -(t:ℂ)*conj (phase (hat p t))*hat v t * Complex.I_sq

theorem Mode.identity (h : Mode p ν L v t) (ht : 0 < t) :
    bend p ν L t * (‖paired p ν t‖ + (paired p ν t).re) =
      t * transverse (hat p t) (hat v t)^2 := by
  have hh : L * (paired p ν t).im = t * transverse (hat p t) (hat v t) := by
    have hh := congrArg Complex.im h
    rw [Complex.im_ofReal_mul,Complex.sub_im,Complex.ofReal_im,sub_zero,
      Complex.im_ofReal_mul] at hh
    exact hh
  rw [bend,defect,← norm_paired p]
  field_simp
  linear_combination L^2 * Complex.sq_norm_sub_sq_re (paired p ν t) +
    congrArg (· ^ 2) hh

theorem Mode.upper (h : Mode p ν L v t) (hp : Best p) (ht : 0 < t) :
    bend p ν L t ≤ factor p t * ‖hat v t‖^2 := by
  have he := congrArg norm h
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos ht,norm_mul,Complex.norm_conj,phase_norm,one_mul] at he
  have hh := congrArg (· ^ 2) he
  rw [mul_pow,sq_abs,mul_pow] at hh
  have hl := scalar_defect (paired p ν t) (radius p t)
  rw [bend,factor,defect,← norm_paired p]
  have hr := radius_pos hp ht
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg L),hh]

theorem Mode.split (h : Mode p ν L v t) (ht : 0 < t) :
    L*(kernel ν t - kernel (law (smooth p)) t) =
      L*defect p ν t + linearTerm p v t := by
  have hh := congrArg Complex.re h
  rw [Complex.re_ofReal_mul,Complex.sub_re,Complex.ofReal_re,Complex.re_ofReal_mul] at hh
  rw [kernel,kernel,defect,linearTerm]
  unfold radius at hh
  field_simp
  linarith only [hh]

end Response

end MathPapers.OneSidedSmoothing
