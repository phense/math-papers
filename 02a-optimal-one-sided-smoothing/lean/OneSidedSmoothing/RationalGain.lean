module

public import OneSidedSmoothing.RationalMoment

/-!
# Rational reduction on the finite histogram simplex
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


open Trial

def ratGain (l : Vec) : ℕ → ℚ
  | 0 => 0
  | n+1 => ratGain l n + mass n * rawMoment l n

def polyLoss (l : Vec) (n : ℕ) (t : ℝ) : ℝ :=
  (1-rootPoly n (ratio l t))/(2*sin (t/2))

def trueLoss (l : Vec) (t : ℝ) : ℝ := (1-ratio l t)/(2*sin (t/2))

def trueGain (l : Vec) : ℝ := ∫ t in Ioc 0 π, trueLoss l t

variable (l : Vec)

theorem trueLoss_eq (hm : 0 < (total l:ℝ)) :
    trueLoss l = fun t ↦ massLoss l t / total l := by
  funext t
  rw [trueLoss,ratio,massLoss,
    show (1:ℝ)-‖poly l t‖/total l = (total l - ‖poly l t‖)/(total l:ℝ) by field_simp]
  ring

theorem polyLoss_integral (hp : 0 < (total l:ℝ)) (n : ℕ) :
    IntegrableOn (polyLoss l n) (Ioc 0 π) ∧
    (∫ t in Ioc 0 π, polyLoss l n t) = (ratGain l n:ℝ) := by
  induction n with
  | zero =>
    rw [show polyLoss l 0 = fun _ ↦ 0 by funext; simp [polyLoss,rootPoly]]
    simp [ratGain]
  | succ n ih =>
    obtain ⟨hi,he⟩ := moment_integral l n hp
    have hg : polyLoss l (n+1) = fun t ↦
        polyLoss l n t + (mass n:ℝ) * momentKernel l n t := by
      funext t
      rw [polyLoss,rootPoly,polyLoss,momentKernel]
      ring
    rw [hg]
    refine ⟨ih.1.add (hi.const_mul _),?_⟩
    rw [integral_add ih.1 (hi.const_mul _),integral_const_mul,he,ih.2,ratGain]
    push_cast
    rfl

theorem trueLoss_integrable (h : ∀ x ∈ l, 0 ≤ x) (hp : 0 < (total l:ℝ))
    (hm : 0 < (total (tails l):ℝ)) :
    IntegrableOn (trueLoss (tails l)) (Ioc 0 π) := by
  rw [trueLoss_eq _ hm]
  exact (loss_integrable l h hp).div_const _

theorem gain_error (h : ∀ x ∈ l, 0 ≤ x) (hp : 0 < (total l:ℝ))
    (hm : 0 < (total (tails l):ℝ)) (n : ℕ) :
    0 ≤ trueGain (tails l) - (ratGain (tails l) n:ℝ) ∧
    trueGain (tails l) - (ratGain (tails l) n:ℝ) ≤ central n * trueGain (tails l) := by
  have hi := trueLoss_integrable l h hp hm
  obtain ⟨hj,he⟩ := polyLoss_integral _ hm n
  have hb (t : ℝ) : ratio (tails l) t ∈ Icc 0 1 :=
    ⟨div_nonneg (norm_nonneg _) hm.le,(div_le_one hm).mpr (poly_bound _ h hp _)⟩
  rw [trueGain,← he,← integral_sub hi hj,← integral_const_mul]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right
      (sub_le_sub_left (rootPoly_bounds n (hb t).1 (hb t).2).1 _) (half_pos ht).le)
  · apply integral_mono_ae (hi.sub' hj) (hi.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [trueLoss,polyLoss,← sub_div,sub_sub_sub_cancel_left,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (rootPoly_bounds n (hb t).1 (hb t).2).2 (half_pos ht).le

theorem gain_bound {a : ℝ} (h : ∀ x ∈ l, 0 ≤ x) (hp : 0 < (total l:ℝ))
    (hm : 0 < (total (tails l):ℝ))
    (hb : 2*total (tails (tails l)) - (total (tails l):ℝ) ≤ 2*total (tails l)*a) :
    seriesValue ≤ log 4 + log a - trueGain (tails l) := by
  rw [trueGain,trueLoss_eq _ hm,integral_div]
  exact trial_upper _ h hp hm hb

theorem gain_budget {a : ℝ} (ha : 1 ≤ a)
    (h : ∀ x ∈ l, 0 ≤ x) (hp : 0 < (total l:ℝ)) (hm : 0 < (total (tails l):ℝ))
    (hb : 2*total (tails (tails l)) - (total (tails l):ℝ) ≤ 2*total (tails l)*(a+1/(12*a))) :
    seriesValue - 1/(12*a^2) ≤ log 4 + log a - trueGain (tails l) ∧
    trueGain (tails l) ≤ 4*a := by
  have hh := gain_bound _ h hp hm hb
  have ha' : 0 < a := by linarith
  have hc := log_le_sub_one_of_pos (show 0 < (a+1/(12*a))/a by positivity)
  rw [log_div (by positivity) ha'.ne',
    show (a+1/(12*a))/a-1 = 1/(12*a^2) by field_simp; ring] at hc
  have hl : seriesValue - 1/(12*a^2) ≤ log 4 + log a - trueGain (tails l) :=
    by linarith only [hh,hc]
  have hg := log_le_sub_one_of_pos (show 0 < 4*a by positivity)
  rw [log_mul (by norm_num) ha'.ne'] at hg
  have he : 1/(12*a^2) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  exact ⟨hl,by linarith only [hl,hg,he,LogModulus.rational_lower]⟩

end Histogram

end MathPapers.OneSidedSmoothing
