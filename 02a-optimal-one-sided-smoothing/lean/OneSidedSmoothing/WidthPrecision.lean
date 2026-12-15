module

public import OneSidedSmoothing.TunedWidth

/-!
# A uniform estimate at the inverse logarithmic scale
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {ε : ℝ}

theorem drift_power_limit (n : ℕ) :
    Tendsto (fun u ↦ (drift u)^n/u) atTop (𝓝 0) := by
  have ht : Tendsto (fun u : ℝ ↦ u/exp seriesValue) atTop atTop :=
    tendsto_id.atTop_div_const (exp_pos _)
  have he := ((log_ratio n).comp ht).const_mul ((2:ℝ)^n/exp seriesValue)
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  simp only [Function.comp_apply,log_div hu.ne' (exp_pos _).ne',log_exp,drift,mul_pow]
  field_simp

theorem drift_limit : Tendsto (fun u ↦ drift u/u) atTop (𝓝 0) := by
  simpa only [pow_one] using drift_power_limit 1

theorem widthRemainder_limit :
    Tendsto (fun u ↦ u*widthRemainder u) atTop (𝓝 0) := by
  have he := ((drift_power_limit 3).const_mul 2).add ((drift_power_limit 2).const_mul 4)
  simp only [mul_zero,add_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  simp only [widthRemainder]
  field_simp

theorem tuned_control (hε : 0 < ε) :
    ∀ᶠ u in atTop, tuned u ∈ Icc (1/2:ℝ) 1 ∧ u * widthCost u (tuned u) ≤ ε ∧
      ∀ a, 0 < a → u^2*(√a-√(tuned u))^2 - ε ≤ u*widthCost u a := by
  filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop seriesValue),
    drift_limit.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    widthRemainder_limit.eventually (gt_mem_nhds hε)] with u hu hd hh he
  have hn := div_nonneg (show 0 ≤ drift u by unfold drift;linarith) hu.le
  obtain ⟨hl,hr⟩ := tuned_bounds hu ⟨hn,hh.le⟩
  refine ⟨⟨by unfold tuned;linarith,by unfold tuned;linarith⟩,
    (mul_le_mul_of_nonneg_left hl hu.le).trans he.le,?_⟩
  intro a ha
  linarith only [he,mul_le_mul_of_nonneg_left (hr _ ha) hu.le]

theorem precision_allowance (c : ℝ) (n : ℕ) :
    Tendsto (fun u ↦ u * allowance (c*u^n) (scale u)) atTop (𝓝 0) := by
  refine (allowance_limit c (n+1)).congr (fun u ↦ ?_)
  unfold allowance
  ring

end Prime

end MathPapers.OneSidedSmoothing
