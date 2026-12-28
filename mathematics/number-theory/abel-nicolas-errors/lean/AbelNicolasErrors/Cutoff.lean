-- SPDX-License-Identifier: CC-BY-4.0
module

public import AbelNicolasErrors.Windows
public import AbelNicolasErrors.Lag
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Order.IntermediateValue

/-! # The missing tail is a translate of the profile difference -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval ComplexConjugate
namespace MathPapers.AbelNicolas
noncomputable section

open SignedAbel

lemma tail_translation (g : ℝ → ℝ) (L : ℝ) :
    (∫ t in Ioi L, g t) = ∫ s in Ioi (0:ℝ), g (L+s) := by
  rw [← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self L (μ := volume) (f := (Ioi L).indicator g),← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  simp only [Set.indicator,mem_Ioi,lt_add_iff_pos_right]

theorem omitted_tail (F : ℝ → ℝ) (d L u : ℝ) :
    (∫ t in Ioi L, kernel t * F (u+d*t)) =
      kernel L * (F (u+d*L) - recovery d F (u+d*L)) := by
  rw [tail_translation,recovery,sub_sub_cancel,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [kernel,kernel,kernel,mul_add,exp_add,mul_assoc]
  ring_nf

def admissible (L : ℝ → ℝ) : Prop := ∀ᶠ u in atTop, 0 ≤ L u ∧ L u ≤ u/2

def successful (d : ℝ) (L f g : ℝ → ℝ) : Prop :=
  (fun u ↦ window d (L u) f u - g u) =O[atTop] (fun u : ℝ ↦ u⁻¹)

def missing (d : ℝ) (L : ℝ → ℝ) (F G : K → ℝ) (u : ℝ) : ℝ :=
  kernel (L u) * (F (orbit (u+d*L u)) - G (orbit (u+d*L u)))

variable {L f g : ℝ → ℝ} {d : ℝ} {F G : K → ℝ}

theorem residual (hd : |d| ≤ 1) (ha : admissible L) (hc : Continuous F)
    (hm : ∀ᶠ u in atTop, AEStronglyMeasurable (fun t ↦ f (u+d*t))
      (volume.restrict (Ioc 0 (L u))))
    (hf : (fun u ↦ f u - F (orbit u)) =O[atTop] (fun u : ℝ ↦ u⁻¹))
    (hg : (fun u ↦ g u - G (orbit u)) =O[atTop] (fun u : ℝ ↦ u⁻¹))
    (ht : ∀ v, G (orbit v) = recovery d (F ∘ orbit) v) :
    (fun u ↦ window d (L u) f u - g u - missing d L F G u) =O[atTop]
      (fun u : ℝ ↦ u⁻¹) := by
  obtain ⟨C,hC,U,hU,he⟩ := eventually_abs_div hf
  obtain ⟨D,_,V,_,he'⟩ := eventually_abs_div hg
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hb (v : ℝ) : |(F ∘ orbit) v| ≤ M := by
    simpa only [Real.norm_eq_abs,Function.comp_apply] using hM (orbit v) (mem_univ _)
  refine IsBigO.of_bound (5*C+D) ?_
  filter_upwards [ha,hm,eventually_ge_atTop (2*U),eventually_ge_atTop V] with u hu hm' h h'
  have hp : 0 < u := by linarith
  have hw := window_deviation hd hu.1 hu.2 hp hC hm' (hc.comp orbit_cont) hb
    (fun v hv ↦ he v (by linarith))
  rw [omitted_tail,← ht,← ht] at hw
  change |window d (L u) f u - G (orbit u) - missing d L F G u| ≤ 5*C/u at hw
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (inv_pos.mpr hp).le,
    show window d (L u) f u - g u - missing d L F G u =
      window d (L u) f u - G (orbit u) - missing d L F G u - (g u - G (orbit u)) by ring]
  exact (abs_sub ..).trans ((add_le_add hw (he' u h')).trans_eq (by ring))

theorem future_residual (rh : RiemannHypothesis) (ha : admissible L) :
    (fun u ↦ window 1 (L u) X u - Y u - missing 1 L abel nicolas u) =O[atTop]
      (fun u : ℝ ↦ u⁻¹) := by
  refine residual (by norm_num) ha (abel_cont rh) ?_ (abel_rate rh) (nicolas_rate rh)
    (fun v ↦ (profile_recovery rh v).1)
  filter_upwards [eventually_gt_atTop b] with u hu
  simp only [one_mul]
  exact ((future_X_cont rh hu).mono
    (show Ioc 0 (L u) ⊆ Ici 0 from fun _ ht ↦ ht.1.le)).aestronglyMeasurable measurableSet_Ioc

theorem past_residual (rh : RiemannHypothesis) (ha : admissible L) :
    (fun u ↦ window (-1) (L u) Y u - X u - missing (-1) L nicolas abel u) =O[atTop]
      (fun u : ℝ ↦ u⁻¹) := by
  refine residual (by norm_num) ha (nicolas_cont rh) ?_ (nicolas_rate rh) (abel_rate rh)
    (fun v ↦ (profile_recovery rh v).2)
  filter_upwards with u
  exact (measurable_Y.comp (by fun_prop : Measurable (fun t : ℝ ↦ u+(-1)*t))).aestronglyMeasurable

lemma success_iff (hr : (fun u ↦ window d (L u) f u - g u - missing d L F G u) =O[atTop]
      (fun u : ℝ ↦ u⁻¹)) :
    successful d L f g ↔ missing d L F G =O[atTop] (fun u : ℝ ↦ u⁻¹) := by
  unfold successful
  constructor
  · intro h
    simpa only [sub_sub_cancel] using h.sub hr
  · intro h
    simpa only [sub_add_cancel] using hr.add h

lemma large_windows (hc : Continuous F) (hc' : Continuous G)
    (hL : ∀ᶠ u in atTop, 2 * log u ≤ L u) (d : ℝ) :
    missing d L F G =O[atTop] (fun u : ℝ ↦ u⁻¹) := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hc.sub hc').continuousOn
  refine IsBigO.of_bound M ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),hL] with u hu hl
  have hk : kernel (L u) ≤ u⁻¹ := by
    rw [← kernel_log hu,kernel,kernel]
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left hl (by norm_num))
  rw [missing,norm_mul,Real.norm_of_nonneg (kernel_pos _).le,
    Real.norm_of_nonneg (inv_pos.mpr hu).le,mul_comm M]
  exact mul_le_mul hk (hM _ (mem_univ _)) (norm_nonneg _) (by positivity)

lemma undo_time_change {φ : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn φ (Ici a))
    (ht : Tendsto φ atTop atTop) (hf : Tendsto (f ∘ φ) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨w,hw⟩ := eventually_atTop.1 ((eventually_ge_atTop a).and
    (Metric.tendsto_nhds.mp hf ε hε))
  have hs := intermediate_value_Ici (hc.mono (Ici_subset_Ici.mpr (hw w le_rfl).1)) ht
  filter_upwards [eventually_ge_atTop (φ w)] with v hv
  obtain ⟨u,hu,rfl⟩ := hs hv
  exact (hw u hu).2

lemma successful_vanishes (hd : |d| ≤ 1) (ha : admissible L)
    {w : ℝ} (hc : ContinuousOn L (Ici w))
    (hL : Tendsto (fun u ↦ exp (L u/2) / u) atTop (𝓝 0))
    (ho : missing d L F G =O[atTop] (fun u : ℝ ↦ u⁻¹)) :
    Tendsto (fun v ↦ F (orbit v) - G (orbit v)) atTop (𝓝 0) := by
  let φ (u : ℝ) := u + d*L u
  have hφ : ContinuousOn φ (Ici w) := continuousOn_id.add (continuousOn_const.mul hc)
  have ht : Tendsto φ atTop atTop := by
    refine tendsto_atTop.2 fun k ↦ ?_
    filter_upwards [ha,eventually_ge_atTop (2*k)] with u h hu
    have hh := mul_le_mul_of_nonneg_right (abs_le.mp hd).1 h.1
    unfold φ
    linarith [h.2]
  refine undo_time_change hφ ht ?_
  obtain ⟨C,hC,U,_,he⟩ := eventually_abs_div ho
  have hb := hL.const_mul C
  rw [mul_zero] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop U] with u hu
  have h := he u hu
  rw [missing,abs_mul,abs_of_pos (kernel_pos _),kernel,
    show -(1/2)*L u = -(L u/2) by ring,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at h
  rw [Function.comp_apply,Real.norm_eq_abs]
  exact h.trans_eq (by ring)

lemma gap_persists (rh : RiemannHypothesis) :
    ¬ Tendsto (fun v ↦ abel (orbit v) - nicolas (orbit v)) atTop (𝓝 0) := by
  intro h
  have hc : Continuous (fun z ↦ (abel z - nicolas z)^2) :=
    ((abel_cont rh).sub (nicolas_cont rh)).pow 2
  have ht := orbit_mean hc
  rw [square_gap rh] at ht
  have hz := h.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hz
  exact (sixth_bounds rh).1.ne (tendsto_nhds_unique
    (mean_vanish (fun _ _ ↦ (hc.comp orbit_cont).intervalIntegrable _ _) hz) ht)

/-- A continuously varying truncation shorter by a diverging additive amount
cannot retain the required rate, even for these specific arithmetic data. -/
theorem short_windows_fail (rh : RiemannHypothesis) (ha : admissible L)
    {w : ℝ} (hc : ContinuousOn L (Ici w))
    (hL : Tendsto (fun u ↦ exp (L u/2) / u) atTop (𝓝 0)) :
    ¬ successful 1 L X Y ∧ ¬ successful (-1) L Y X := by
  constructor
  · intro h
    exact gap_persists rh (successful_vanishes (by norm_num) ha hc hL
      ((success_iff (future_residual rh ha)).mp h))
  · intro h
    have hv := successful_vanishes (by norm_num : |(-1:ℝ)| ≤ 1) ha hc hL
      ((success_iff (past_residual rh ha)).mp h)
    exact gap_persists rh (by simpa only [neg_sub,neg_zero] using hv.neg)

/-- The additive deficit in Theorem 5 gives the rescaled length used above. -/
theorem short_windows_fail_of_deficit (rh : RiemannHypothesis) (ha : admissible L)
    {w : ℝ} (hc : ContinuousOn L (Ici w))
    (hd : Tendsto (fun u ↦ 2 * log u - L u) atTop atTop) :
    ¬ successful 1 L X Y ∧ ¬ successful (-1) L Y X := by
  refine short_windows_fail rh ha hc ?_
  refine (tendsto_exp_neg_atTop_nhds_zero.comp (hd.atTop_div_const two_pos)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  change exp (-((2 * log u - L u) / 2)) = exp (L u/2) / u
  rw [show -((2 * log u - L u) / 2) = L u / 2 - log u by ring, exp_sub, exp_log hu]

lemma log_admissible {r : ℝ} (hr : 0 ≤ r) : admissible (fun u ↦ r * log u) := by
  have ht := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).bound
    (show 0 < 1 / (2*(r+1)) by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),ht] with u hu hl
  have hp := log_nonneg hu
  rw [rpow_one,Real.norm_of_nonneg hp,Real.norm_of_nonneg (by linarith : 0 ≤ u),
    one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hl
  exact ⟨mul_nonneg hr hp,by nlinarith⟩

lemma log_short {r : ℝ} (hr : r < 2) :
    Tendsto (fun u ↦ exp (r * log u / 2) / u) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg_atTop (by linarith : 0 < 1-r/2)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  rw [neg_sub,rpow_sub_one hu.ne',rpow_def_of_pos hu]
  ring_nf

theorem sharp_windows (rh : RiemannHypothesis) {r : ℝ} (hr : 0 ≤ r) :
    (successful 1 (fun u ↦ r * log u) X Y ↔ 2 ≤ r) ∧
    (successful (-1) (fun u ↦ r * log u) Y X ↔ 2 ≤ r) := by
  have ha := log_admissible hr
  rcases lt_or_ge r 2 with h|h
  · have hc : ContinuousOn (fun u ↦ r * log u) (Ici (1:ℝ)) :=
      continuousOn_const.mul (continuousOn_id.log fun u hu ↦ (zero_lt_one.trans_le hu).ne')
    obtain ⟨hf,hp⟩ := short_windows_fail rh ha hc (log_short h)
    exact ⟨iff_of_false hf h.not_ge,iff_of_false hp h.not_ge⟩
  have hl : ∀ᶠ u in atTop, 2 * log u ≤ r * log u := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
    exact mul_le_mul_of_nonneg_right h (log_nonneg hu)
  exact ⟨iff_of_true ((success_iff (future_residual rh ha)).mpr
    (large_windows (abel_cont rh) (nicolas_cont rh) hl _)) h,
    iff_of_true ((success_iff (past_residual rh ha)).mpr
    (large_windows (nicolas_cont rh) (abel_cont rh) hl _)) h⟩

end
end MathPapers.AbelNicolas
