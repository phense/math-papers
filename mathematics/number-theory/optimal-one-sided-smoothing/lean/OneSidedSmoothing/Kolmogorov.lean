module

public import OneSidedSmoothing.SineEstimate

/-!
# Global quadratic stability in Kolmogorov distance
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {v p : ℝ → ℝ} {a L e : ℝ} {ν μ : Measure ℝ}

theorem sine_point (h : Variation ν μ v) (x : ℝ) :
    |v x| ≤ ∫ t in Ioi 0, |(hat v t).im| := by
  rcases le_or_gt x 0 with hx|hx
  · rw [h.left x hx,abs_zero]
    exact integral_nonneg (fun _ ↦ abs_nonneg _)
  have he (y : ℝ) : representative v y = v y :=
    back_hat h.l1 h.fourier h.continuous.continuousAt
  have hh := sine_inverse h.l1 h.fourier ((he (-x)).trans (h.left _ (by linarith)))
  rw [he] at hh
  have hi : IntegrableOn (fun t ↦ |(hat v t).im|) (Ioi 0) := h.fourier.im.abs.integrableOn
  calc
    _ ≤ π/2*|v x| := le_mul_of_one_le_left (abs_nonneg _) (by linarith [pi_gt_three])
    _ = |∫ t in Ioi 0, sineTest v x t| := by rw [hh,abs_mul,abs_of_pos (by positivity : 0 < π/2)]
    _ ≤ _ := abs_integral_le_integral_abs.trans (integral_mono
      (integrable_sine h.l1 h.fourier x).abs.integrableOn hi (fun t ↦ by
        rw [sineTest,abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)))

theorem point_test (hp : Best p) (h : Variation ν (law (smooth p)) v)
    (hn : LawAt ν (first (smooth p))) (fn : FiniteCost ν)
    (hδ : J ν-J (law (smooth p)) ≤ 1) (he : 0 ≤ e) (x : ℝ) :
    e*|v x| ≤ e^2*250000000000*(J ν-J (law (smooth p))) + 32 := by
  have hx := (mul_le_mul_of_nonneg_left (sine_point h x) he).trans (sine_deficit hp h hn fn he)
  have hm := hp.stability_base hn fn
  have hh : π * tailSquare ν (law (smooth p)) + (J ν - J (law (smooth p))) ≤
      250000000000*(J ν-J (law (smooth p))) := by
    have hz : 0 ≤ tailSquare ν (law (smooth p)) := squareMass_nonneg _
    linarith only [hm,mul_le_mul_of_nonneg_right pi_lt_four.le hz,
      hp.optimal hn fn,sq_nonneg (tailDistance ν (law (smooth p)))]
  linarith only [hx,mul_le_mul_of_nonneg_left hh (sq_nonneg e),hδ,benchmark hp,
    mul_le_mul_of_nonneg_left hp.norm_bound pi_pos.le,pi_lt_four]

theorem uniform_stability_base (hp : Best p) (hn : LawAt ν (first (smooth p)))
    (fn : FiniteCost ν) (x : ℝ) :
    (surv ν x-surv (law (smooth p)) x)^2 ≤ 32000000000000*(J ν-J (law (smooth p))) := by
  obtain ⟨v,hv⟩ := variation_exists hn hp.1.smooth_window.at_first fn hp.1.smooth_window.finite
  have := hn.1
  have := hp.1.smooth_window.prob
  rw [← variation_point hv]
  rcases le_or_gt (J ν-J (law (smooth p))) 1 with h|h
  · rcases eq_or_ne (v x) 0 with hx|hx
    · rw [hx,zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr (hp.optimal hn fn))
    have ht := point_test hp hv hn fn h (show 0 ≤ 64/|v x| by positivity) x
    have hh := mul_le_mul_of_nonneg_right ht (sq_nonneg |v x|)
    field_simp at hh
    rw [← sq_abs]
    linarith only [hh]
  · have ha : |v x| ≤ 1 := by
      rw [variation_point hv,abs_le]
      constructor <;> linarith only [surv_nonneg ν x,surv_le_one ν x,
        surv_nonneg (law (smooth p)) x,surv_le_one (law (smooth p)) x]
    have hb := pow_le_pow_left₀ (abs_nonneg (v x)) ha 2
    rw [sq_abs] at hb
    linarith only [hb,h]

theorem kolmogorov (hp : Best p) (ha : 0 < a) (hn : LawAt ν a) (fn : FiniteCost ν) (x : ℝ) :
    (surv ν x-surv (optimizer p a) x)^2 ≤
      32000000000000*(J ν-(optimalValue p-log a)) := by
  have hm := hp.1.smooth_window.first_pos
  have hs := div_pos hm ha
  have hu := hn.dilate hs
  rw [div_mul_cancel₀ _ ha.ne'] at hu
  obtain ⟨hi,he⟩ := finiteCost_dilate_and_value hs fn
  have hh := uniform_stability_base hp hu hi (first (smooth p)/a*x)
  have hw : dilate (first (smooth p)/a) (optimizer p a) = law (smooth p) := by
    rw [optimizer,← inv_div];exact dilate_inverse (div_pos ha hm) _
  rw [he,log_div hm.ne' ha.ne'] at hh
  have ht := congrArg (fun μ ↦ surv μ (first (smooth p)/a*x)) hw
  rw [surv_dilate hs,inv_mul_cancel_left₀ hs.ne'] at ht hh
  rw [← ht] at hh
  unfold optimalValue
  linarith only [hh]

end Response

end MathPapers.OneSidedSmoothing
