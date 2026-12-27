-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.Cost. See PROVENANCE.md.
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.EReal.Basic

/-!
# The cost of a probability law

We use angular frequencies. The real integral is used under `FiniteCost`.
The extended value distinguishes an infinite tail from a zero integral.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal

namespace MathPapers.FiniteBandFourierOptimization

def LawAt (μ : Measure ℝ) (m : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, 0 ≤ x) ∧ Integrable id μ ∧ (∫ x, x ∂μ) = m

def kernel (μ : Measure ℝ) (t : ℝ) : ℝ :=
  (‖charFun μ t‖ - if t ≤ 1 then 1 else 0) / t

def FiniteCost (μ : Measure ℝ) : Prop := IntegrableOn (kernel μ) (Ioi 0)

def J (μ : Measure ℝ) : ℝ := ∫ t in Ioi 0, kernel μ t

open scoped Classical in
def extendedJ (μ : Measure ℝ) : EReal :=
  if FiniteCost μ then (J μ : EReal) else ⊤

def dilate (s : ℝ) (μ : Measure ℝ) : Measure ℝ := μ.map (fun x ↦ s * x)

theorem LawAt.dilate {μ : Measure ℝ} {m s : ℝ} (h : LawAt μ m) (hs : 0 < s) :
    LawAt (FiniteBandFourierOptimization.dilate s μ) (s*m) := by
  obtain ⟨hp, hx, hi, he⟩ := h
  have hm : Measurable (fun x : ℝ ↦ s * x) := by fun_prop
  unfold FiniteBandFourierOptimization.dilate
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hp, ?_, ?_, ?_⟩
  · exact ae_map_iff hm.aemeasurable (measurableSet_le measurable_const measurable_id)
      |>.mpr (hx.mono fun x hxx ↦ mul_nonneg hs.le hxx)
  · exact (integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable).mpr
      (hi.const_mul s)
  · rw [integral_map hm.aemeasurable
      (show AEStronglyMeasurable (fun x : ℝ ↦ x) _ from measurable_id.aestronglyMeasurable), integral_const_mul, he]

theorem LawAt.chord {μ : Measure ℝ} {m : ℝ} (h : LawAt μ m) (t : ℝ) :
    ‖charFun μ t - 1‖ ≤ |t| * m := by
  obtain ⟨hp, hx, hi, he⟩ := h
  have H (x : ℝ) :
      ‖Complex.exp (t * (x : ℂ) * Complex.I) - 1‖ ≤ |t| * |x| := by
    rw [mul_comm _ Complex.I, ← Complex.ofReal_mul, ← abs_mul, ← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have hI : Integrable (fun x : ℝ ↦ Complex.exp (t * (x : ℂ) * Complex.I)) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [charFun_apply_real, show (1 : ℂ) = ∫ _ : ℝ, (1 : ℂ) ∂μ by simp,
    ← integral_sub hI (integrable_const _)]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← he, ← integral_const_mul]
  exact integral_mono_ae (hI.sub (integrable_const (1 : ℂ))).norm (hi.const_mul _)
    (hx.mono fun x hxx ↦ by simpa [abs_of_nonneg hxx] using H x)

theorem LawAt.near_zero {μ : Measure ℝ} {m : ℝ} (h : LawAt μ m) :
    IntegrableOn (kernel μ) (Ioc 0 1) := by
  have := h.1
  have hm : Measurable (kernel μ) := by
    unfold kernel
    exact (continuous_charFun.measurable.norm.sub
      (Measurable.ite (measurableSet_le measurable_id measurable_const)
        measurable_const measurable_const)).div measurable_id
  refine (integrableOn_const (C := m) (s := Ioc (0 : ℝ) 1) (μ := volume)
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [kernel, ite_eq_left ht.2, Real.norm_eq_abs, abs_div, abs_of_pos ht.1, div_le_iff₀ ht.1]
  have hc := (abs_norm_sub_norm_le (charFun μ t) 1).trans (h.chord t)
  simpa [abs_of_pos ht.1, mul_comm] using hc

theorem LawAt.finite_iff {μ : Measure ℝ} {m : ℝ} (h : LawAt μ m) :
    FiniteCost μ ↔ IntegrableOn (fun t ↦ ‖charFun μ t‖ / t) (Ioi 1) := by
  have he : EqOn (kernel μ) (fun t ↦ ‖charFun μ t‖ / t) (Ioi 1) := by
    intro t ht
    simp [kernel, not_le.mpr (mem_Ioi.mp ht)]
  rw [← integrableOn_congr_fun he measurableSet_Ioi, FiniteCost,
    ← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1), integrableOn_union]
  exact and_iff_right h.near_zero

theorem LawAt.conv {μ ν : Measure ℝ} {a b : ℝ} (hμ : LawAt μ a) (hν : LawAt ν b) :
    LawAt (μ ∗ ν) (a+b) := by
  have := hμ.1
  have := hν.1
  have hi := hμ.2.2.1.comp_fst ν
  have hj := hν.2.2.1.comp_snd μ
  have hm : Measurable (fun z : ℝ × ℝ ↦ z.1 + z.2) := by fun_prop
  unfold Measure.conv
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance,?_,?_,?_⟩
  · refine (ae_map_iff hm.aemeasurable (measurableSet_le measurable_const measurable_id)).mpr ?_
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hm)).mpr ?_
    exact hμ.2.1.mono fun x hx ↦ hν.2.1.mono fun y hy ↦ add_nonneg hx hy
  · exact (integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable).mpr
      (hi.add hj)
  · rw [integral_map hm.aemeasurable (show AEStronglyMeasurable (fun x : ℝ ↦ x) _ from measurable_id.aestronglyMeasurable)]
    change (∫ x, id x.1 + id x.2 ∂μ.prod ν) = a + b
    rw [integral_add hi hj, integral_fun_fst id, integral_fun_snd id]
    simp [hμ.2.2.2,hν.2.2.2]

/-- The compensator for a change of truncation in the logarithmic integral. -/
def charge (a b t : ℝ) : ℝ :=
  ((if t ≤ b then 1 else 0) - (if t ≤ a then 1 else 0)) / t

private theorem charge_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (charge a b) (Ioi 0) ∧ (∫ t in Ioi 0, charge a b t) = log (b/a) := by
  have he : charge a b = (Ioc a b).indicator (fun t ↦ t⁻¹) := by
    funext t
    by_cases h : t ≤ a
    · simp [charge, h, h.trans hab, Set.indicator, not_lt.mpr h]
    · simp [charge, h, Set.indicator, lt_of_not_ge h]
      split <;> simp
  rw [he]
  have hi : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc a b) :=
    (continuousOn_id.inv₀ (s := Icc a b) fun t ht ↦ (ha.trans_le ht.1).ne').integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  refine ⟨(hi.integrable_indicator measurableSet_Ioc).integrableOn, ?_⟩
  rw [setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (show Ioc a b ⊆ Ioi 0 from fun _ ht ↦ ha.trans ht.1),
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]

theorem charge_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (charge a b) (Ioi 0) ∧ (∫ t in Ioi 0, charge a b t) = log (b/a) := by
  rcases le_total a b with hab | hba
  · exact charge_le ha hab
  · obtain ⟨hi, he⟩ := charge_le hb hba
    rw [show charge a b = fun t ↦ -charge b a t by
      funext t; unfold charge; ring]
    refine ⟨hi.neg, ?_⟩
    rw [integral_neg, he, log_div ha.ne' hb.ne', log_div hb.ne' ha.ne']
    ring

/-- The angular-frequency subtraction contributes exactly minus the logarithm of scale. -/
theorem finiteCost_dilate_and_value {μ : Measure ℝ} {s : ℝ} (hs : 0 < s) (h : FiniteCost μ) :
    FiniteCost (dilate s μ) ∧ J (dilate s μ) = J μ - log s := by
  obtain ⟨hi, he⟩ := charge_integral one_pos (inv_pos.mpr hs)
  have hc : IntegrableOn (fun t ↦ kernel μ (s*t)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff _ _ hs, mul_zero]; exact h
  have hb : kernel (dilate s μ) = fun t ↦ s * kernel μ (s*t) + charge 1 s⁻¹ t := by
    funext t
    have hh : s*t ≤ 1 ↔ t ≤ s⁻¹ := by rw [mul_comm, ← le_div_iff₀ hs, one_div]
    simp only [kernel, dilate, charFun_map_mul, hh, charge]
    rw [div_mul_eq_div_div, mul_div_assoc', mul_div_cancel₀ _ hs.ne']
    ring
  unfold FiniteCost J
  rw [hb]
  refine ⟨(hc.const_mul s).add hi, ?_⟩
  rw [integral_add (hc.const_mul s) hi, he, integral_const_mul,
    integral_comp_mul_left_Ioi _ _ hs, mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs.ne',
    one_mul, div_one, log_inv, sub_eq_add_neg]

end MathPapers.FiniteBandFourierOptimization
