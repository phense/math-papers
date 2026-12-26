module

public import OneSidedSmoothing.LogKernel

/-!
# The exact quadratic transformation law for logarithmic cost
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {a b s : ℝ} {μ : Measure ℝ}

theorem log_charge_le (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun t ↦ log t * charge a b t) (Ioi 0) ∧
    (∫ t in Ioi 0, log t * charge a b t) = (log b)^2/2 - (log a)^2/2 := by
  have he : (fun t ↦ log t * charge a b t) =
      (Ioc a b).indicator (fun t ↦ log t / t) := by
    funext t
    by_cases h : t ≤ a
    · simp [charge, h, h.trans hab, Set.indicator, not_lt.mpr h]
    · simp [charge, h, Set.indicator, lt_of_not_ge h]
      split <;> simp [div_eq_mul_inv]
  rw [he]
  have hc : ContinuousOn (fun t ↦ log t / t) (Icc a b) := by
    have hn : ∀ t ∈ Icc a b, t ≠ 0 := fun _ ht ↦ (ha.trans_le ht.1).ne'
    exact (continuousOn_id.log hn).div continuousOn_id hn
  have hi : IntegrableOn (fun t ↦ log t / t) (Ioc a b) :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine ⟨(hi.integrable_indicator measurableSet_Ioc).integrableOn, ?_⟩
  rw [setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (show Ioc a b ⊆ Ioi 0 from fun _ ht ↦ ha.trans ht.1),
    ← intervalIntegral.integral_of_le hab]
  have hd (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun x ↦ (log x)^2/2) (log t/t) t := by
    rw [uIcc_of_le hab] at ht
    convert ((hasDerivAt_log (ha.trans_le ht.1).ne').pow 2).div_const 2 using 1
    simp; ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab |>.mpr hi)

theorem log_charge (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t ↦ log t * charge a b t) (Ioi 0) ∧
    (∫ t in Ioi 0, log t * charge a b t) = (log b)^2/2 - (log a)^2/2 := by
  rcases le_total a b with hab | hba
  · exact log_charge_le ha hab
  · obtain ⟨hi, he⟩ := log_charge_le hb hba
    rw [show (fun t ↦ log t * charge a b t) = fun t ↦ -(log t * charge b a t) by
      funext t; unfold charge; ring]
    exact ⟨hi.neg,by rw [integral_neg,he];ring⟩

theorem dilate_K (hs : 0 < s) (h : FiniteCost μ)
    (hi : IntegrableOn (logKernel μ) (Ioi 0)) :
    IntegrableOn (logKernel (dilate s μ)) (Ioi 0) ∧
    K (dilate s μ) = K μ - log s * J μ + (log s)^2/2 := by
  obtain ⟨hc,he⟩ := log_charge zero_lt_one (inv_pos.mpr hs)
  have hj := Integrable.const_mul h (log s)
  have h₀ : IntegrableOn (shifted μ s) (Ioi 0) := hi.sub hj
  have h₁ : IntegrableOn (fun t ↦ shifted μ s (s*t)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff _ _ hs, mul_zero]; exact h₀
  have he' : (∫ t in Ioi 0, shifted μ s t) = K μ - log s * J μ := by
    unfold shifted; rw [integral_sub hi hj,integral_const_mul];rfl
  have hb : logKernel (dilate s μ) = fun t ↦
      s * shifted μ s (s*t) + log t * charge 1 s⁻¹ t := by
    funext t
    by_cases ht : t = 0
    · simp [ht,shifted,logKernel,kernel]
    have hh : s*t ≤ 1 ↔ t ≤ s⁻¹ := by rw [mul_comm, ← le_div_iff₀ hs, one_div]
    simp only [shifted,logKernel,kernel,dilate,charFun_map_mul,hh,charge,
      log_mul hs.ne' ht]
    field_simp
    ring
  unfold K
  rw [hb]
  refine ⟨(h₁.const_mul s).add hc, ?_⟩
  rw [integral_add (h₁.const_mul s) hc, he, integral_const_mul,
    integral_comp_mul_left_Ioi _ _ hs, mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs.ne',
    one_mul, he', log_one,log_inv]
  unfold K
  ring

end Prime

end MathPapers.OneSidedSmoothing
