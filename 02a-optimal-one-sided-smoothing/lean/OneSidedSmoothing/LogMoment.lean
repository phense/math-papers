module

public import OneSidedSmoothing.RadialComparison

/-!
# A logarithmic moment estimate without a complex half-plane argument
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace LogModulus

open LogEnergy

variable {p : ℝ → ℝ} {t : ℝ}

theorem smooth_norm (hp : Window p) (ht : 0 < t) :
    ‖1-hat p t‖ = first p*t*‖charFun (law (smooth p)) t‖ := by
  have hh := congrArg norm (hp.transform t)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hp.first_pos ht),
    norm_mul,Complex.norm_I,one_mul] at hh
  exact hh.symm

theorem smooth_ne (hp : Window p) (ht : 0 < t) :
    0 < ‖charFun (law (smooth p)) t‖ := by
  have hh := norm_pos_iff.mpr (sub_ne_zero.mpr (hp.hat_ne_one ht.ne').symm)
  rw [smooth_norm hp ht] at hh
  exact pos_of_mul_pos_right hh (mul_pos hp.first_pos ht).le

theorem compensated_end (hp : Window p) (ht : 0 < t) :
    compensated p 1 t = logLoss (law (smooth p)) t := by
  simp only [compensated,reference,width,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,
    one_mul,zero_add,add_zero,Complex.ofReal_one,smooth_norm hp ht]
  rw [log_pow,log_mul (mul_pos hp.first_pos ht).ne' (smooth_ne hp ht).ne',logLoss]
  push_cast
  ring

theorem compensated_limit (hp : Window p) (ht : 0 < t) :
    Tendsto (fun n ↦ compensated p (radius n) t) atTop (𝓝 (logLoss (law (smooth p)) t)) := by
  rw [← compensated_end hp ht]
  have hc : ContinuousAt (fun r ↦ compensated p r t) 1 := by
    have hh : reference p 1 t ≠ 0 := by
      simp only [reference,width,sub_self,zero_add,zero_pow (by decide : 2 ≠ 0),one_mul,
        zero_mul,add_zero]
      exact pow_ne_zero _ (mul_pos hp.first_pos ht).ne'
    have hn : ‖1-((1:ℝ):ℂ)*hat p t‖ ≠ 0 := by
      rw [Complex.ofReal_one,one_mul]
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hp.hat_ne_one ht.ne').symm)
    have h₁ : Continuous (fun r ↦ reference p r t) := by unfold reference width; fun_prop
    have h₂ : Continuous (fun r : ℝ ↦ ‖1-(r:ℂ)*hat p t‖) := by fun_prop
    exact (((h₁.continuousAt.log hh).div_const _).sub (h₂.continuousAt.log hn)).div_const _
  exact hc.tendsto.comp radius_limit

theorem log_moment_upper (hp : Window p) :
    IntegrableOn (logLoss (law (smooth p))) (Ioi 0) ∧
    (∫ t in Ioi 0, logLoss (law (smooth p)) t) ≤ first (smooth p) * (π/2) := by
  have := hp.smooth_window.prob
  refine (fatou_with_poles (s := univ) (F := fun n ↦ compensated p (radius n))
    (μ := volume.restrict (Ioi 0)) (b := fun _ ↦ 0) (integrable_zero _ _ _)
    (f := logLoss (law (smooth p))) ?_ (fun n ↦ (compensated_integral hp (radius_mem n)).1)
    ?_ (fun n ↦ (compensated_integral hp (radius_mem n)).2.le) ?_).2
  · unfold logLoss
    exact continuous_charFun.measurable.norm.log.neg.div (measurable_id.pow_const 2)
  · intro n
    exact (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ compensated_nonneg hp (radius_mem n) ht
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      ⟨fun _ ↦ compensated_limit hp ht,fun hn ↦ (hn (mem_univ t)).elim⟩

end LogModulus

end MathPapers.OneSidedSmoothing
