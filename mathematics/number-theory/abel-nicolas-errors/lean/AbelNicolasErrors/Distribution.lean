-- SPDX-License-Identifier: CC-BY-4.0
module

public import AbelNicolasErrors.Forward
public import SignedAbelRemainder.Support

/-! # Logarithmic means with prime jumps and an arbitrary fixed time shift -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval ComplexConjugate
namespace MathPapers.AbelNicolas
noncomputable section

open SignedAbel
open PaperLib.EulerProduct

def observations (h u : ℝ) : ℝ × ℝ := (X u,Y (u+h))

def modelPair (h : ℝ) (z : K) : ℝ × ℝ := (abel z,nicolas (orbit h * z))

def jointLaw (h : ℝ) : Measure (ℝ × ℝ) := law (modelPair h)

def averageFrom (s : ℝ) (f : ℝ → ℝ) (U : ℝ) : ℝ :=
  (U-s)⁻¹ * ∫ u in s..U, f u

def LimitLaw (s h : ℝ) (ν : Measure (ℝ × ℝ)) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ g : BoundedContinuousFunction (ℝ × ℝ) ℝ,
    Tendsto (averageFrom s (g ∘ observations h)) atTop (𝓝 (∫ y, g y ∂ν))

theorem model_cont (rh : RiemannHypothesis) (h : ℝ) : Continuous (modelPair h) :=
  (abel_cont rh).prodMk ((nicolas_cont rh).comp
    ((continuous_const (y := orbit h)).mul continuous_id'))

lemma observation_limit (rh : RiemannHypothesis) (h : ℝ) :
    Tendsto (fun u ↦ observations h u - modelPair h (orbit u)) atTop (𝓝 0) := by
  have hx := (abel_rate rh).trans_tendsto tendsto_inv_atTop_zero
  have hy := ((nicolas_rate rh).trans_tendsto tendsto_inv_atTop_zero).comp
    (tendsto_atTop_add_const_right _ h tendsto_id)
  have he (u : ℝ) : orbit (u+h) = orbit h * orbit u := by rw [add_comm,orbit_add]
  change Tendsto (fun u ↦ Y (u+h) - nicolas (orbit (u+h))) atTop (𝓝 0) at hy
  simp only [he] at hy
  exact hx.prodMk_nhds hy

lemma modified_floor (x : ℝ) :
    modifiedMertensRem (⌊x⌋₊:ℝ) = modifiedMertensRem x := by
  simp only [modifiedMertensRem_def,mertensLogSum_def,Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast]

/-- On any compact interval the step factor takes only finitely many values.
The total real logarithm is used only for the disposable initial segment. -/
lemma observations_local (rh : RiemannHypothesis) (h : ℝ) {g : ℝ × ℝ → ℝ}
    (hg : Continuous g) : Local (g ∘ observations h) := by
  intro U hu
  let S : Set (ℝ × ℕ) := Icc b U ×ˢ Iic ⌊exp (U+h)⌋₊
  let p (v : ℝ × ℕ) := exp ((v.1+h)/2) * (v.1+h) * modifiedMertensRem (v.2:ℝ) - 2
  have hc : IsCompact S := isCompact_Icc.prod (finite_Iic _).isCompact
  have hp : Continuous p := by
    have hc' : Continuous (fun n : ℕ ↦ modifiedMertensRem (n:ℝ)) := continuous_of_discreteTopology
    exact ((by fun_prop : Continuous (fun v : ℝ × ℕ ↦ exp ((v.1+h)/2) * (v.1+h))).mul
      (hc'.comp continuous_snd)).sub continuous_const
  have hx : ContinuousOn (fun v : ℝ × ℕ ↦ X v.1) S :=
    (X_cont rh hu).comp continuous_fst.continuousOn (fun _ hv ↦ hv.1)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    (hg.comp_continuousOn (hx.prodMk hp.continuousOn))
  have hm : AEStronglyMeasurable (observations h) (volume.restrict (Ioc b U)) :=
    (((X_cont rh hu).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).prodMk
      (measurable_Y.comp (by fun_prop : Measurable (fun u : ℝ ↦ u+h))).aestronglyMeasurable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu]
  refine IntegrableOn.of_bound (by simp) (hg.comp_aestronglyMeasurable hm) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu'
  have hv : (u,⌊exp (u+h)⌋₊) ∈ S :=
    ⟨⟨hu'.1.le,hu'.2⟩,Nat.floor_mono (exp_monotone (add_le_add_left hu'.2 h))⟩
  simpa only [Function.comp_apply,observations,Y,p,modified_floor] using hC _ hv

lemma change_start {s z : ℝ} (hs : b ≤ s) {f : ℝ → ℝ} (hi : Local f)
    (ht : Tendsto (timeMean f) atTop (𝓝 z)) :
    Tendsto (averageFrom s f) atTop (𝓝 z) := by
  have h0 : Tendsto (fun U : ℝ ↦ (U-s)⁻¹) atTop (𝓝 0) := by
    simp only [sub_eq_add_neg]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have he := ((tendsto_const_nhds (x := (1:ℝ))).add
    (h0.const_mul (s-b))).mul ht |>.sub (h0.mul_const (∫ u in b..s, f u))
  rw [mul_zero,add_zero,one_mul,zero_mul,sub_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop s] with U hU
  have hx := hi s hs
  have hy := hx.symm.trans (hi U (hs.trans hU.le))
  rw [timeMean,averageFrom,smul_eq_mul,← intervalIntegral.integral_add_adjacent_intervals hx hy]
  have h1 := sub_pos.mpr hU
  have h2 := sub_pos.mpr (hs.trans_lt hU)
  field_simp
  ring

/-- All continuous tests, including any polynomial. The average may start
at any fixed point on the common arithmetic domain. -/
theorem joint_mean (rh : RiemannHypothesis) {s h : ℝ} (hs : log 3 ≤ s)
    (_hs' : log 3 ≤ s+h) {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    Tendsto (averageFrom s (g ∘ observations h)) atTop (𝓝 (∫ y, g y ∂jointLaw h)) := by
  have hb : b ≤ s := (log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 3)).trans hs
  have hc := model_cont rh h
  have hi := observations_local rh h hg
  have hf := (hg.comp hc).comp orbit_cont
  have he := mean_vanish
    (fun U hu ↦ (hi U hu).sub (hf.intervalIntegrable _ _))
    (test_vanish hc (observation_limit rh h) hg)
  have ht := he.add (orbit_mean (hg.comp hc))
  rw [zero_add] at ht
  rw [jointLaw,law_integral hc hg]
  refine change_start hb hi (ht.congr' ?_)
  filter_upwards [eventually_ge_atTop b] with U hU
  rw [mean_sub (hi U hU) (hf.intervalIntegrable _ _),sub_add_cancel]

theorem joint_distribution (rh : RiemannHypothesis) {s h : ℝ} (hs : log 3 ≤ s)
    (hs' : log 3 ≤ s+h) (ν : Measure (ℝ × ℝ)) :
    LimitLaw s h ν ↔ ν = jointLaw h := by
  have hm : LimitLaw s h (jointLaw h) :=
    ⟨law_probability (model_cont rh _),fun g ↦ joint_mean rh hs hs' g.continuous⟩
  refine ⟨fun hn ↦ ?_,fun e ↦ e.symm ▸ hm⟩
  let _ := hn.1
  let _ := hm.1
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦
    tendsto_nhds_unique (hn.2 g) (hm.2 g)

theorem support_eq (rh : RiemannHypothesis) (h : ℝ) :
    (jointLaw h).support = range (modelPair h) := law_support (model_cont rh _)

end
end MathPapers.AbelNicolas
