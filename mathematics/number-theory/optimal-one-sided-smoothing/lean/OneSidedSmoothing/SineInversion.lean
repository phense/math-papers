module

public import OneSidedSmoothing.ResponseRepresentative

/-!
# Recovering point values from the Dirichlet pairing
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {v : ℝ → ℝ} {x : ℝ}

def sineTest (v : ℝ → ℝ) (x t : ℝ) := sin (t*x) * (hat v t).im

theorem integrable_sine (hl : Integrable v) (hf : Integrable (hat v)) (x : ℝ) : Integrable (sineTest v x) := by
  have hc := continuous_hat hl
  refine hf.im.norm.mono' (by unfold sineTest; apply Measurable.aestronglyMeasurable;fun_prop)
    (ae_of_all _ fun t ↦ ?_)
  rw [sineTest,norm_mul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)

theorem sine_inverse (hl : Integrable v) (hf : Integrable (hat v))
    (hx : representative v (-x) = 0) :
    (∫ t in Ioi 0, sineTest v x t) = π/2*representative v x := by
  have hi : Integrable (fun t ↦ (wave (-t) x*hat v t).re) := (inverse_integrable hf x).re
  have hj : Integrable (fun t ↦ (wave (-t) (-x)*hat v t).re) := (inverse_integrable hf (-x)).re
  have he (t : ℝ) :
      (wave (-t) x*hat v t).re - (wave (-t) (-x)*hat v t).re = 2*sineTest v x t := by
    rw [wave_flip t (-x),neg_neg,← wave_conj,Complex.mul_re,Complex.mul_re,
      Complex.conj_re,Complex.conj_im,wave,← Complex.ofReal_mul,
      Complex.exp_ofReal_mul_I_im,sineTest]
    ring
  have hh : (∫ t, (wave (-t) x*hat v t).re) - (∫ t, (wave (-t) (-x)*hat v t).re) =
      2 * (2 * ∫ t in Ioi 0, sineTest v x t) := by
    have hc : ∀ t, sineTest v x (-t) = sineTest v x t :=
      fun t ↦ by simp [sineTest,hat_neg]
    rw [← integral_sub hi hj]
    simp only [he,integral_const_mul,integral_even_half (integrable_sine hl hf x) hc]
  have hb (y : ℝ) : (∫ t, (wave (-t) y*hat v t).re) = 2*π*representative v y := by
    rw [representative,back,
      mul_div_cancel₀ _ (by positivity)]
    exact integral_re (inverse_integrable hf y)
  rw [hb x,hb (-x),hx] at hh
  linarith only [hh]

end Response

end MathPapers.OneSidedSmoothing
