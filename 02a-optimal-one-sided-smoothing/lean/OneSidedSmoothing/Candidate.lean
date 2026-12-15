module

public import OneSidedSmoothing.Inverse

/-!
# A one-sided family attaining the expansion through the constant term
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {p : ℝ → ℝ} {μ : Measure ℝ} {s u ε : ℝ}

theorem width_limit : Tendsto width atTop (𝓝 0) := by
  change Tendsto (fun u ↦ scale u/(2*π)) atTop (𝓝 0)
  simpa only [zero_div] using scale_limit.div_const (2*π)

theorem exp_loss_power (n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun u ↦ (exp (c*width u)-1)*u^n) atTop (𝓝 0) := by
  have hh := (power_scale_limit n).div_const (2*π)
  rw [zero_div] at hh
  have ht := (width_limit.const_mul c)
  rw [mul_zero] at ht
  have hu := hh.const_mul (2*c)
  rw [mul_zero] at hu
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u h
    exact mul_nonneg (sub_nonneg.mpr (one_le_exp (mul_nonneg hc (width_pos h).le))) (pow_nonneg h.le _)
  · filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop (0 : ℝ)]
      with u h h'
    have h₀ := mul_nonneg hc (width_pos h').le
    have hx := Real.abs_exp_sub_one_le (show |c*width u| ≤ 1 by rw [abs_of_nonneg h₀]; exact h.le)
    rw [abs_of_nonneg h₀] at hx
    refine (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hx) (pow_nonneg h'.le n)).trans_eq ?_
    unfold width
    ring

theorem Side.bounded_unbias (hs : Side s) (hu : 0 < u) (hd : width u ≤ 1/32)
    (hc : ∀ᵐ y ∂μ, y ∈ Icc (0:ℝ) 8) :
    ∀ᵐ r ∂unbias μ s (width u), r ∈ Icc (1/2:ℝ) 2 := by
  refine tilt_ae _ _ (show Measurable (ratioMap s (width u)) by unfold ratioMap; fun_prop)
    measurableSet_Icc ?_
  filter_upwards [hc] with y hy
  have hh := hs.size (width_pos hu) hy
  have ht := abs_le.mp (abs_exp_sub_one_le (by linarith : |s*width u*y| ≤ 1))
  unfold ratioMap
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem Side.window_bound {a : ℝ} (hs : Side s) (hRH : RiemannHypothesis)
    (hu : 0 < u) (hl : LawAt μ a) (hb : ∀ᵐ y ∂μ, y ∈ Icc (0:ℝ) 8)
    (hf : Summable (fee (amplitude μ) (scale u))) :
    Dilation s (unbias μ s (width u)) ∧ Summable (mellinFee (unbias μ s (width u))) ∧
    primeCost u (unbias μ s (width u)) ≤ exp (8*width u) * budget u (scale u) a μ := by
  have hd := width_pos hu
  have := hl.1
  have h := hs.unbias_dilation hd hb
  obtain ⟨hi,he⟩ := h.cost hs hu hRH
  rw [hs.inverse_law hd hb] at hi he
  rw [hs.inverse_avg hd hb] at he
  refine ⟨h,hi.mpr hf,?_⟩
  rw [he,budget,mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right ((hs.inverse_bound hd hb).trans
    (exp_le_exp.mpr (by linarith : 4*width u ≤ 8*width u))) (spectral_nonneg _ _))
  refine (mul_le_mul_of_nonneg_left (hs.inverse_pole hd hl hb) (poleFactor_pos u).le).trans_eq ?_
  rw [← mul_assoc,mul_left_comm (poleFactor u),width_eq,mul_assoc]

end Prime

end MathPapers.OneSidedSmoothing
