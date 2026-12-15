module

public import OneSidedSmoothing.LogTransverse

/-!
# A square-integrable multiplier and the two ends of the cost integral
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {p u : ℝ → ℝ} {ν μ : Measure ℝ} {a b : ℝ}

theorem logPhase_integrable (hp : Best p) :
    IntegrableOn (fun t ↦ logPhase p t ^ 2) (Ioi 1) := by
  obtain ⟨C,hC,h⟩ := Regularity.fourier_decay hp
  have hc := continuous_hat hp.1.l1
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) zero_lt_one
  refine (hi.const_mul ((12*C)^2)).mono'
    (by unfold logPhase; apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h₁ := (mem_Ioi.mp ht).le
  have h₀ := zero_lt_one.trans (mem_Ioi.mp ht)
  have hl := log_le_self (rpow_nonneg h₀.le (1/4:ℝ))
  rw [log_rpow h₀] at hl
  have h' := h t
  rw [abs_of_pos h₀] at h'
  have hb : logPhase p t ≤ 12*C*t^(-(3/4:ℝ)) := by
    have he : t^(-(3/4:ℝ)) * t = t^(1/4:ℝ) := by rw [← rpow_add_one h₀.ne']; norm_num
    apply le_of_mul_le_mul_right _ h₀
    rw [mul_assoc (12*C),he,logPhase,mul_assoc]
    have hm : 2*(log t+2) ≤ 12*t^(1/4:ℝ) := by
      linarith only [hl,one_le_rpow h₁ (by norm_num : 0 ≤ (1/4:ℝ))]
    rw [mul_comm ‖hat p t‖]
    exact (mul_le_mul hm h' (by positivity) (by positivity)).trans_eq (by ring)
  have hn : 0 ≤ logPhase p t := by unfold logPhase; have := log_nonneg h₁; positivity
  have hh := pow_le_pow_left₀ hn hb 2
  rw [mul_pow,← rpow_mul_natCast h₀.le] at hh
  norm_num at hh
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hh

theorem upper_tail_fee (ha : LawAt ν a) (fn : FiniteCost ν) :
    (∫ t in Ioi 1, kernel ν t) ≤ J ν + a := by
  have hi := ha.near_zero
  have hi' := IntegrableOn.mono_set fn (Ioi_subset_Ioi zero_le_one)
  have hn : IntegrableOn (fun _ ↦ -a) (Ioc (0:ℝ) 1) :=
    integrableOn_const (by rw [Real.volume_Ioc];finiteness)
  have hl : (∫ _ in Ioc (0:ℝ) 1, -a) ≤ ∫ t in Ioc 0 1, kernel ν t := by
    refine setIntegral_mono_on hn hi measurableSet_Ioc fun t ht ↦ ?_
    have hc := (abs_norm_sub_norm_le (charFun ν t) 1).trans (ha.chord t)
    rw [abs_of_pos ht.1,norm_one] at hc
    rw [kernel,ite_eq_left ht.2,le_div_iff₀ ht.1]
    linarith only [(abs_le.mp hc).1]
  rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left zero_le_one,one_smul] at hl
  rw [J,← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi hi hi']
  linarith

theorem rebate_small_integral (hu : Variation ν μ u) (ha : LawAt ν a) (hb : LawAt μ b)
    (hi : IntegrableOn (logRebate ν μ u) (Ioc 0 1)) :
    (∫ t in Ioc 0 1, logRebate ν μ u t) ≤ 4 * tailDistance ν μ := by
  obtain ⟨hg,hg'⟩ := log_band zero_lt_one
  have hc : IntegrableOn (fun _ ↦ (2:ℝ)) (Ioc (0:ℝ) 1) :=
    integrableOn_const (by rw [Real.volume_Ioc];finiteness)
  have ht := hg.const_mul 2
  have hb' : IntegrableOn (fun t ↦ (2+2*(log 1-log t))*tailDistance ν μ) (Ioc 0 1) :=
    (hc.add ht).mul_const _
  refine (setIntegral_mono_on hi hb' measurableSet_Ioc fun t h ↦ rebate_near hu ha hb h).trans_eq ?_
  rw [integral_mul_const,integral_add hc ht,integral_const_mul,hg',setIntegral_const,
    Real.volume_real_Ioc,sub_zero,max_eq_left zero_le_one,one_smul]
  ring

end Prime

end MathPapers.OneSidedSmoothing
