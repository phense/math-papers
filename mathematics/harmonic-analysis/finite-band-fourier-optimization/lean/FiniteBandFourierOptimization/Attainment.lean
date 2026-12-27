-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch (Existence, MassShift, Blend, MassBlend, CutoffMinimum). See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Objective
public import FiniteBandFourierOptimization.Foundation.Angular
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Attainment under a weakly compact mean budget and convexity under mixing
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

open BoundedContinuousFunction

def budget : Set (ProbabilityMeasure ℝ) :=
  {μ | (∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x) ∧
    (∫⁻ x, ENNReal.ofReal |x| ∂(μ : Measure ℝ)) ≤ 1}

private theorem budget_closed : IsClosed budget := by
  refine isClosed_of_closure_subset ?_
  intro μ hμ
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp hμ
  have ho : ∀ G, IsOpen G → (μ : Measure ℝ) G ≤
      liminf (fun i ↦ (v i : Measure ℝ) G) atTop :=
    fun _ hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hG
  constructor
  · have hb : (μ : Measure ℝ) (Iio 0) ≤ 0 := by
      refine (ho _ isOpen_Iio).trans (liminf_le_of_frequently_le ?_)
      exact (Eventually.of_forall fun i ↦ by
        simpa [ae_iff, not_le, Iio] using (hv i).1).frequently
    simpa [ae_iff, not_le, Iio] using hb
  · have hc : Continuous (fun x : ℝ ↦ |x|) := continuous_abs
    have hl := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      (μs := fun i ↦ (v i : Measure ℝ)) hc (fun x ↦ abs_nonneg x) ho
    exact hl.trans (liminf_le_of_frequently_le
      (Eventually.of_forall fun i ↦ (hv i).2).frequently)

/-- The weakly compact relaxation allows first moments up to one. -/
theorem budget_compact : IsCompact budget := by
  rw [← budget_closed.closure_eq]
  refine isCompact_closure_of_isTightMeasureSet
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr ?_)
  intro ε hε
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr hε.ne')
  have hn0 := lt_of_le_of_lt (bot_le : (0 : ℝ≥0∞) ≤ ε⁻¹) hn
  refine ⟨Icc (-(n : ℝ)) n, isCompact_Icc, ?_⟩
  rintro _ ⟨μ,hμ,rfl⟩
  have hm : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal |x|) (μ : Measure ℝ) := by fun_prop
  refine (measure_mono ?_).trans ((meas_ge_le_lintegral_div hm hn0.ne'
    (ENNReal.natCast_ne_top n)).trans ?_)
  · intro x hx
    have ha : (n : ℝ) ≤ |x| := le_of_not_ge fun h ↦ hx (abs_le.mp h)
    simpa using ENNReal.ofReal_le_ofReal ha
  · refine (ENNReal.div_le_div_right hμ.2 _).trans ?_
    rw [one_div, ENNReal.inv_le_iff_inv_le]
    exact hn.le

theorem mem_budget_iff (μ : ProbabilityMeasure ℝ) :
    μ ∈ budget ↔ ∃ m ≤ 1, LawAt μ m := by
  constructor
  · rintro ⟨hp,hm⟩
    have h : (∫⁻ x, ENNReal.ofReal x ∂(μ : Measure ℝ)) ≤ 1 := by
      refine le_trans ?_ hm
      exact lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (le_abs_self x)
    have hi : Integrable (fun x : ℝ ↦ x) (μ : Measure ℝ) :=
      ⟨measurable_id.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).mpr
        (h.trans_lt ENNReal.one_lt_top)⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hi hp, ENNReal.ofReal_le_one] at h
    exact ⟨_,h,inferInstance,hp,hi,rfl⟩
  · rintro ⟨m,hm,_,hp,hi,he⟩
    refine ⟨hp, ?_⟩
    have hx : (fun x : ℝ ↦ ENNReal.ofReal |x|) =ᵐ[(μ : Measure ℝ)]
        fun x ↦ ENNReal.ofReal x :=
      hp.mono fun x h ↦ by simp [abs_of_nonneg h]
    rw [lintegral_congr_ae hx, ← ofReal_integral_eq_lintegral_ofReal
      (show Integrable (fun x : ℝ ↦ x) (μ : Measure ℝ) from hi) hp, he, ENNReal.ofReal_le_one]
    exact hm

namespace Plane

variable {ν : Measure ℝ} {a h : ℝ}

def move (h : ℝ) (ν : Measure ℝ) := ν.map (fun x ↦ x+h)

theorem move_law (hn : LawAt ν a) (hh : 0 ≤ h) :
    LawAt (move h ν) (a+h) := by
  have := hn.1
  have hd : LawAt (Measure.dirac h) h := by
    refine ⟨inferInstance,?_,integrable_dirac (by simp),?_⟩ <;> simp [hh]
  rw [move,← Measure.conv_dirac]
  exact hn.conv hd

theorem move_kernel (h : ℝ) (ν : Measure ℝ) : kernel (move h ν) = kernel ν := by
  funext t
  rw [kernel,kernel,move,charFun_map_add_const,norm_mul]
  simp [Complex.norm_exp]

end Plane

namespace LogEnergy

def blend (μ ν : Measure ℝ) (s : ℝ) :=
  ENNReal.ofReal s • μ + ENNReal.ofReal (1-s) • ν

variable {μ ν : Measure ℝ} {a s : ℝ}

theorem blend_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hs : s ∈ Icc (0:ℝ) 1) (hf : Integrable f μ) (hg : Integrable f ν) :
    (∫ x, f x ∂blend μ ν s) = s • (∫ x, f x ∂μ) + (1-s) • (∫ x, f x ∂ν) := by
  rw [blend,integral_add_measure (hf.smul_measure ENNReal.ofReal_ne_top)
    (hg.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal hs.1,ENNReal.toReal_ofReal (sub_nonneg.mpr hs.2)]

theorem blend_prob [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hs : s ∈ Icc (0:ℝ) 1) : IsProbabilityMeasure (blend μ ν s) := by
  constructor
  simp only [blend,add_apply,smul_apply,measure_univ,smul_eq_mul,mul_one,
    ← ENNReal.ofReal_add hs.1 (sub_nonneg.mpr hs.2)]
  simp

theorem weighted_law {b : ℝ} (h : LawAt μ a) (k : LawAt ν b) (hs : s ∈ Icc (0:ℝ) 1) :
    LawAt (blend μ ν s) (s*a+(1-s)*b) := by
  have := h.1
  have := k.1
  refine ⟨blend_prob hs,?_,?_,?_⟩
  · have hh := ae_iff.mp h.2.1
    have hk := ae_iff.mp k.2.1
    rw [ae_iff,blend,add_apply,smul_apply,smul_apply,hh,hk]
    simp
  · exact (h.2.2.1.smul_measure ENNReal.ofReal_ne_top).add_measure
      (k.2.2.1.smul_measure ENNReal.ofReal_ne_top)
  · rw [blend_integral (f := fun x ↦ x) hs h.2.2.1 k.2.2.1,h.2.2.2,k.2.2.2,
      smul_eq_mul,smul_eq_mul]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem blend_char (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) :
    charFun (blend μ ν s) t = s • charFun μ t + (1-s) • charFun ν t := by
  have hi (η : Measure ℝ) [IsProbabilityMeasure η] : Integrable (wave t) η :=
    (integrable_const (1:ℝ)).mono' (by unfold wave; fun_prop) (ae_of_all _ fun x ↦ by simp)
  simp only [charFun_apply_real]
  exact blend_integral hs (hi μ) (hi ν)

end LogEnergy

namespace Plane

open LogEnergy (blend blend_char weighted_law blend_prob)

variable {ν μ : Measure ℝ} {a b w t : ℝ}

theorem mixed_norm [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hw : w ∈ Icc (0:ℝ) 1) (t : ℝ) :
    ‖charFun (blend ν μ w) t‖ ≤ w*‖charFun ν t‖+(1-w)*‖charFun μ t‖ := by
  rw [blend_char hw]
  apply (norm_add_le _ _).trans_eq
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hw.1,
    Real.norm_of_nonneg (sub_nonneg.mpr hw.2)]

end Plane

namespace Cutoff

open Plane

open BoundedContinuousFunction

variable {ν μ : Measure ℝ} {a b T w t : ℝ}

theorem budget_bound (hn : LawAt ν a) (ha : a ≤ 1) (ht : 0 < t) :
    ‖kernel ν t‖ ≤ 1 := by
  have := hn.1
  rw [kernel,Real.norm_eq_abs,abs_div,abs_of_pos ht,div_le_one ht]
  split_ifs with h
  · have hc := (abs_norm_sub_norm_le (charFun ν t) 1).trans (hn.chord t)
    rw [norm_one,abs_of_pos ht] at hc
    exact hc.trans (mul_le_of_le_one_right ht.le ha)
  rw [sub_zero,abs_of_nonneg (norm_nonneg _)]
  exact (norm_charFun_le_one t).trans (le_of_not_ge h)

theorem budget_continuous (T : ℝ) :
    ContinuousOn (fun ν : ProbabilityMeasure ℝ ↦ shortCost ν T) budget := by
  intro μ _
  change Tendsto (fun ν : ProbabilityMeasure ℝ ↦ ∫ t in Ioc 0 T, kernel ν t)
    (𝓝[budget] μ) (𝓝 (∫ t in Ioc 0 T, kernel μ t))
  have hi : IntegrableOn (fun _ ↦ (1:ℝ)) (Ioc 0 T) :=
    integrableOn_const (by rw [Real.volume_Ioc];finiteness)
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun ν ↦ (measurable_kernel ν).aestronglyMeasurable) ?_ hi ?_
  · filter_upwards [self_mem_nhdsWithin] with ν hν
    obtain ⟨a,ha,hn⟩ := (mem_budget_iff ν).mp hν
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact budget_bound hn ha ht.1
  filter_upwards with t
  have hc : Tendsto (fun ν : ProbabilityMeasure ℝ ↦ charFun ν t) (𝓝 μ)
      (𝓝 (charFun μ t)) := by
    simp_rw [charFun_eq_integral_innerProbChar]
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
      (show Tendsto id (𝓝 μ) (𝓝 μ) from tendsto_id) (innerProbChar t)
  exact ((hc.norm.sub_const _).div_const _).mono_left nhdsWithin_le_nhds

theorem unit_exists (T : ℝ) : ∃ ν : Measure ℝ, Solves ν 1 T := by
  let trial : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  have ht : trial ∈ budget := (mem_budget_iff trial).mpr ⟨0, zero_le_one, point_law le_rfl⟩
  obtain ⟨μ,hb,hmin⟩ := budget_compact.exists_isMinOn ⟨trial,ht⟩ (budget_continuous T)
  obtain ⟨a,ha,hn⟩ := (mem_budget_iff μ).mp hb
  have hl := move_law hn (sub_nonneg.mpr ha)
  rw [show a+(1-a) = 1 by ring] at hl
  refine ⟨_,hl,?_⟩
  intro ν hν
  let w : ProbabilityMeasure ℝ := ⟨ν,hν.1⟩
  have hw := (mem_budget_iff w).mpr ⟨1,le_rfl,hν⟩
  rw [shortCost,move_kernel]
  exact hmin hw

theorem convex_cost (hn : LawAt ν a) (hm : LawAt μ b) (hw : w ∈ Icc (0:ℝ) 1) (T : ℝ) :
    shortCost (LogEnergy.blend ν μ w) T ≤ w*shortCost ν T+(1-w)*shortCost μ T := by
  have := hn.1
  have := hm.1
  have hi := (finite_segment hn T).const_mul w
  have hj := (finite_segment hm T).const_mul (1-w)
  have he := finite_segment (LogEnergy.weighted_law hn hm hw) T
  rw [shortCost,shortCost,shortCost,← integral_const_mul,← integral_const_mul,← integral_add' hi hj]
  refine setIntegral_mono_on he (hi.add hj) measurableSet_Ioc ?_
  intro t ht
  simp only [Pi.add_apply,kernel,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ ht.1.le
  linarith only [mixed_norm (ν:=ν) (μ:=μ) hw t]

end Cutoff

end MathPapers.FiniteBandFourierOptimization
