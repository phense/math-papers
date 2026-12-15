module

public import OneSidedSmoothing.Mellin

/-!
# Lower bound uniform over arbitrary random one-sided dilations
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {ν : Measure ℝ} {p : ℝ → ℝ} {ε s u : ℝ}

theorem primeCost_pole (ν : Measure ℝ) (u : ℝ) :
    poleFactor u * displacement ν ≤ primeCost u ν := by
  refine le_add_of_nonneg_right (tsum_nonneg fun i ↦ ?_)
  unfold mellinFee
  positivity

theorem Dilation.lower (h : Dilation s ν) (hs : Side s) (hu : 0 < u)
    (hRH : RiemannHypothesis) :
    average ν Real.sqrt * budget u (scale u) (logMean ν (width u)) (logLaw ν (width u))
      ≤ primeCost u ν := by
  rw [(h.cost hs hu hRH).2,budget,mul_add]
  refine add_le_add_left ?_ _
  have hh := mul_le_mul_of_nonneg_left (h.pole_bound (width_pos hu)).2 (poleFactor_pos u).le
  rw [mul_left_comm (poleFactor u),← mul_assoc (poleFactor u),width_eq] at hh
  exact hh

theorem Dilation.comparison (h : Dilation s ν) (hs : Side s) (hu : 0 < u)
    (hRH : RiemannHypothesis) (hc : primeCost u ν ≤ u^2) :
    budget u (scale u) (logMean ν (width u)) (logLaw ν (width u)) ≥ 0 ∧
    (1-u^2/poleFactor u) * budget u (scale u) (logMean ν (width u)) (logLaw ν (width u))
      ≤ primeCost u ν := by
  have hh := (h.pole_bound (width_pos hu)).1
  have ht := add_nonneg (mul_nonneg hu.le (mean_nonneg hh))
    (spectral_nonneg (logLaw ν (width u)) (scale u))
  refine ⟨ht,le_trans (mul_le_mul_of_nonneg_right ?_ ht) (h.lower hs hu hRH)⟩
  have hb : displacement ν ≤ u^2/poleFactor u := by
    rw [le_div_iff₀ (poleFactor_pos u),mul_comm]
    exact (primeCost_pole ν u).trans hc
  linarith [(abs_le.mp h.loss).1]

theorem pole_limit (n : ℕ) :
    Tendsto (fun u ↦ u^n/poleFactor u) atTop (𝓝 0) := by
  have h := (power_exp_limit n).div_const (2*π)
  rw [zero_div] at h
  refine h.congr' (Eventually.of_forall fun u ↦ ?_)
  change u^n * exp (-(u/2))/(2*π) = u^n / poleFactor u
  rw [poleFactor,exp_neg]
  ring

end Prime

end MathPapers.OneSidedSmoothing
