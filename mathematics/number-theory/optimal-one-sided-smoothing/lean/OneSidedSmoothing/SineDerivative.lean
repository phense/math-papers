module

public import OneSidedSmoothing.LaplaceSquare
public import OneSidedSmoothing.Fatou

/-!
# Recovering one full derivative from the sine transform on a half-line
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open Prime

variable {v : ℝ → ℝ} {a : ℝ}

def weight (a t : ℝ) := t^2/(1+(t/a)^2)

theorem weight_le (a t : ℝ) : weight a t ≤ t^2 :=
  div_le_self (sq_nonneg t) (le_add_of_nonneg_right (sq_nonneg _))

theorem weight_identity (ha : 0 < a) (t : ℝ) :
    weight a t = a^2 - a^3/2*(2*a/(a^2+t^2)) := by
  unfold weight
  field_simp
  ring

theorem square_cancellation (hv : Both v) (hs : ∀ x ≤ 0, v x = 0) :
    (∫ t, (hat v t * hat v t).re) = 0 := by
  have hh := hv.hat_convolution hv 0
  have he (y : ℝ) : v y * v (0-y) = 0 := by
    rcases le_or_gt y 0 with h|h
    · simp [hs _ h]
    · rw [hs _ (by linarith : 0-y ≤ 0),mul_zero]
  rw [show (∫ t, (hat v t * hat v t).re) = (∫ t, hat v t * hat v t).re from
    integral_re (show Integrable (fun t ↦ hat v t * hat v t) from
      hv.hat_two.integrable_mul hv.hat_two)]
  simp only [wave_zero,one_mul,he,integral_zero,Complex.ofReal_zero,mul_zero] at hh
  rw [hh,Complex.zero_re]

def quadratic (v : ℝ → ℝ) (t : ℝ) := (hat v t * hat v t).re

theorem weighted_square (hv : Both v) (hs : ∀ x ≤ 0, v x = 0) (ha : 0 < a) :
    Integrable (fun t ↦ weight a t * quadratic v t) ∧
    (∫ t, weight a t * quadratic v t) = -π * a^3 * (laplace v a)^2 := by
  have hi : Integrable (quadratic v) := by
    have hh : Integrable (fun t ↦ hat v t * hat v t) := hv.hat_two.integrable_mul hv.hat_two
    exact hh.re
  have he' : (∫ t, quadratic v t) = 0 := square_cancellation hv hs
  obtain ⟨hj,he⟩ := poisson_square hv hs ha
  have h (t : ℝ) : weight a t * quadratic v t =
      a^2 * quadratic v t - a^3/2*(2*a/(a^2+t^2) * (hat v t * hat v t).re) := by
    rw [weight_identity ha,sub_mul,mul_assoc]
    rfl
  simp only [h]
  refine ⟨(hi.const_mul _).sub (hj.const_mul _),?_⟩
  rw [integral_sub (hi.const_mul _) (hj.const_mul _),integral_const_mul,
    integral_const_mul,he,he']
  ring

def sineWeight (v : ℝ → ℝ) (t : ℝ) := t^2*(hat v t).im^2
def jetWeight (v : ℝ → ℝ) (t : ℝ) := t^2*‖hat v t‖^2

theorem sine_estimate (hv : Both v) (hs : ∀ x ≤ 0, v x = 0)
    (hi : Integrable (sineWeight v)) (ha : 0 < a) :
    Integrable (fun t ↦ weight a t * ‖hat v t‖^2) ∧
    (∫ t, weight a t * ‖hat v t‖^2) ≤ 2*∫ t, sineWeight v t := by
  obtain ⟨hk,he⟩ := weighted_square hv hs ha
  have hc := continuous_hat hv.l1
  have hh : Integrable (fun t ↦ weight a t * (hat v t).im^2) := by
    refine hi.mono' (by unfold weight;apply Measurable.aestronglyMeasurable;fun_prop)
      (ae_of_all _ fun t ↦ ?_)
    have ht : 0 ≤ weight a t := by unfold weight;positivity
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ weight a t * (hat v t).im^2)]
    exact mul_le_mul_of_nonneg_right (weight_le _ _) (sq_nonneg _)
  have heq (t : ℝ) : weight a t * ‖hat v t‖^2 =
      weight a t * quadratic v t + 2*(weight a t * (hat v t).im^2) := by
    rw [quadratic,Complex.mul_re]
    linear_combination weight a t * Complex.sq_norm_sub_sq_re (hat v t)
  simp only [heq]
  refine ⟨hk.add (hh.const_mul _),?_⟩
  rw [integral_add hk (hh.const_mul _),integral_const_mul,he]
  have hl := integral_mono hh hi (fun t ↦ mul_le_mul_of_nonneg_right (weight_le _ _) (sq_nonneg _))
  linarith only [hl,show 0 ≤ π*a^3*laplace v a^2 by positivity]

theorem sine_derivative (hv : Both v) (hs : ∀ x ≤ 0, v x = 0)
    (hi : Integrable (sineWeight v)) :
    Integrable (jetWeight v) ∧ (∫ t, jetWeight v t) ≤ 2 * ∫ t, sineWeight v t := by
  have hc := continuous_hat hv.l1
  let F (n : ℕ) (t : ℝ) := weight (n+1) t * ‖hat v t‖^2
  have hh (n : ℕ) := sine_estimate hv hs hi (by positivity : 0 < (n:ℝ)+1)
  refine (LogEnergy.fatou_with_poles (s := univ) (F := F)
    (integrable_zero ℝ ℝ volume) (by unfold jetWeight;fun_prop)
    (fun n ↦ (hh n).1) (fun n ↦ ae_of_all _ fun t ↦ ?_)
    (fun n ↦ (hh n).2) (ae_of_all _ fun t ↦ ⟨fun _ ↦ ?_,by simp⟩)).2
  · dsimp [F,weight]; positivity
  · have ht : Tendsto (fun n : ℕ ↦ t/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hd := (ht.pow 2).const_add 1
    norm_num at hd
    simpa only [F,weight,jetWeight,div_one,Pi.div_apply] using
      ((tendsto_const_nhds (x := t^2)).div hd one_ne_zero).mul_const (‖hat v t‖^2)

end Response

end MathPapers.OneSidedSmoothing
