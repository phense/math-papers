-- SPDX-License-Identifier: CC-BY-4.0
module

public import AbelNicolasErrors.Distribution

/-! # Past integration of the same continuous primitive -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval ComplexConjugate
namespace MathPapers.AbelNicolas
noncomputable section

open SignedAbel
open PaperLib.EulerProduct

def scaledTail (v : ℝ) : ℝ := exp v / (v+1) * J (exp v)

def tailDensity (v : ℝ) : ℝ := exp v * v / (v+1)^2 * mertensThetaTail (exp v)

def pastDensity (v : ℝ) : ℝ := exp (v/2) / (v+1)^2 * (Y v + 2)

def discrepancy (v : ℝ) : ℝ := tailDensity v + pastDensity v

/-- Only observations of Y on [s,u] occur in this reconstruction. -/
def weightedY (s u : ℝ) : ℝ :=
  2 + u / (u+1) * (Y u + 2) - u^2 * exp (-(u/2)) * ∫ v in s..u, pastDensity v

lemma scaledTail_deriv {v : ℝ} (hv : b ≤ v) :
    HasDerivWithinAt scaledTail (tailDensity v) (Ioi v) v := by
  have hp := b_pos.trans_le hv
  have hx : 2 ≤ exp v := (log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mp hv
  have hs : MapsTo exp (Ioi v) (Ici (exp v)) := fun _ h ↦ exp_monotone (le_of_lt h)
  have he := (right_J hx).comp v (hasDerivAt_exp v).hasDerivWithinAt hs
  have hw := (hasDerivAt_exp v).div ((hasDerivAt_id' v).add_const 1)
    (show v+1 ≠ 0 by positivity)
  refine (hw.hasDerivWithinAt.mul he).congr_deriv ?_
  simp only [Function.comp_apply,Pi.div_apply,J,log_exp,tailDensity]
  field_simp
  ring

lemma tailDensity_cont {s u : ℝ} (hs : b ≤ s) :
    ContinuousOn tailDensity (Icc s u) := by
  have hp : ∀ v ∈ Icc s u, (v+1)^2 ≠ 0 := by
    intro v hv
    have := b_pos.trans_le (hs.trans hv.1)
    positivity
  have hm : MapsTo exp (Icc s u) (Ici 2) := fun _ hv ↦
    (log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mp (hs.trans hv.1)
  exact ((continuous_exp.continuousOn.mul continuousOn_id).div
    (by fun_prop : ContinuousOn (fun v ↦ (v+1)^2) (Icc s u)) hp).mul
      (continuousOn_mertensThetaTail.comp continuous_exp.continuousOn hm)

theorem tail_primitive {s u : ℝ} (hs : b ≤ s) (hu : s ≤ u) :
    (∫ v in s..u, tailDensity v) = scaledTail u - scaledTail s := by
  have hx : 2 ≤ exp s := (log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mp hs
  have hc : ContinuousOn scaledTail (Icc s u) := by
    have hj := (continuous_J hx (exp_monotone hu)).comp
      (continuous_exp.continuousOn (s := Icc s u))
      (fun _ hv ↦ ⟨exp_monotone hv.1,exp_monotone hv.2⟩)
    exact ((continuous_exp.continuousOn (s := Icc s u)).div
      (continuousOn_id.add (continuousOn_const (c := (1:ℝ))))
      (fun v hv ↦ (add_pos (b_pos.trans_le (hs.trans hv.1)) zero_lt_one).ne')).mul hj
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu hc
    (fun v hv ↦ scaledTail_deriv (hs.trans hv.1.le))
    ((tailDensity_cont hs).intervalIntegrable_of_Icc hu)

lemma pastDensity_local (rh : RiemannHypothesis) : Local pastDensity := by
  intro u hu
  have hy : Local Y := by
    simpa only [Function.comp_def,observations,add_zero] using
      observations_local rh 0 continuous_snd
  have hc : ContinuousOn (fun v : ℝ ↦ exp (v/2) / (v+1)^2) (uIcc b u) := by
    rw [uIcc_of_le hu]
    refine (by fun_prop : ContinuousOn (fun v ↦ exp (v/2)) (Icc b u)).div
      (by fun_prop) ?_
    intro v hv
    have := b_pos.trans_le hv.1
    positivity
  exact ((hy u hu).add (intervalIntegrable_const (c := (2:ℝ)))).continuousOn_mul hc

theorem past_integrable (rh : RiemannHypothesis) {s u : ℝ} (hs : b ≤ s) (hu : s ≤ u) :
    IntervalIntegrable pastDensity volume s u :=
  (pastDensity_local rh s hs).symm.trans (pastDensity_local rh u (hs.trans hu))

lemma discrepancy_eq (v : ℝ) :
    discrepancy v = exp v * v / (v+1)^2 *
      (modifiedMertensRem (exp v) + mertensThetaTail (exp v)) := by
  rw [discrepancy,tailDensity,pastDensity,Y,sub_add_cancel]
  generalize modifiedMertensRem (exp v) = Q
  generalize mertensThetaTail (exp v) = H
  rw [exp_split v]
  ring

lemma discrepancy_bound (rh : RiemannHypothesis) :
    ∀ᶠ v in atTop, |discrepancy v| ≤ 8 * v^2 := by
  filter_upwards [modified_tail_bound rh,eventually_gt_atTop (0:ℝ)] with v h hv
  rw [discrepancy_eq,abs_mul,abs_of_pos (by positivity : 0 < exp v * v / (v+1)^2)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ exp v * v / (v+1)^2)).trans ?_
  field_simp
  nlinarith

lemma past_endpoint {u : ℝ} (hu : 0 < u) :
    X u = 2 + u / (u+1) * (Y u + 2) +
      u^2 * exp (-(u/2)) * (scaledTail u - ((u+1)/u)*discrepancy u) := by
  rw [discrepancy_eq,scaledTail,J,log_exp,X,Y,sub_add_cancel]
  generalize modifiedMertensRem (exp u) = Q
  generalize mertensThetaTail (exp u) = H
  generalize VonKochPrimeError.defect (exp u) = D'
  rw [exp_split u,exp_neg]
  field_simp
  ring

theorem past_identity (rh : RiemannHypothesis) {s u : ℝ} (hs : b ≤ s) (hu : s ≤ u) :
    X u - weightedY s u = u^2 * exp (-(u/2)) *
      (scaledTail s + (∫ v in s..u, discrepancy v) - ((u+1)/u)*discrepancy u) := by
  have hi := past_integrable rh hs hu
  have ht : IntervalIntegrable tailDensity volume s u :=
    (tailDensity_cont hs).intervalIntegrable_of_Icc hu
  have he : (∫ v in s..u, discrepancy v) =
      (scaledTail u - scaledTail s) + ∫ v in s..u, pastDensity v := by
    rw [← tail_primitive hs hu,← intervalIntegral.integral_add ht hi]
    rfl
  rw [past_endpoint (b_pos.trans_le (hs.trans hu)),he,weightedY]
  ring

lemma discrepancy_local (rh : RiemannHypothesis) : Local discrepancy :=
  fun u hu ↦ ((tailDensity_cont le_rfl).intervalIntegrable_of_Icc hu).add
    (pastDensity_local rh u hu)

lemma past_integral_bound (rh : RiemannHypothesis) {s : ℝ} (hs : b ≤ s) :
    ∀ᶠ u in atTop, |scaledTail s + ∫ v in s..u, discrepancy v| ≤ 9 * u^3 := by
  obtain ⟨w,hw⟩ := eventually_atTop.1 ((eventually_ge_atTop s).and (discrepancy_bound rh))
  have hsw := (hw w le_rfl).1
  have hw0 := b_pos.trans_le (hs.trans hsw)
  have hd := discrepancy_local rh
  have hi := hd w (hs.trans hsw)
  let c₀ := scaledTail s + ∫ v in s..w, discrepancy v
  filter_upwards [eventually_ge_atTop w,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop |c₀|] with u hu hu1 hc
  have hp := hw0.trans_le hu
  have hb : |∫ v in w..u, discrepancy v| ≤ 8*u^3 := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := w) (b := u) (f := discrepancy) (C := 8*u^2) ?_).trans ?_
    · rw [uIoc_of_le hu]
      intro v hv
      rw [Real.norm_eq_abs]
      exact (hw v hv.1.le).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hw0.trans hv.1).le hv.2 2) (by norm_num))
    · rw [abs_of_nonneg (sub_nonneg.mpr hu)]
      nlinarith [mul_pos (sq_pos_of_pos hp) hw0]
  have hc' : |c₀| ≤ u^3 := by
    refine hc.trans ?_
    have hsq : 1 ≤ u^2 := one_le_pow₀ hu1
    nlinarith [mul_le_mul_of_nonneg_right hsq hp.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals ((hd s hs).symm.trans hi)
    (hi.symm.trans (hd u (hs.trans (hsw.trans hu)))),← add_assoc]
  exact (abs_add_le ..).trans ((add_le_add hc' hb).trans_eq (by ring))

theorem past_bound (rh : RiemannHypothesis) {s : ℝ} (hs : log 3 ≤ s) :
    ∀ᶠ u in atTop, |X u - weightedY s u| ≤ 25 * u^5 * exp (-(u/2)) := by
  have hb : b ≤ s := (log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 3)).trans hs
  filter_upwards [eventually_ge_atTop s,eventually_ge_atTop (1:ℝ),
    past_integral_bound rh hb,discrepancy_bound rh] with u hu hu1 hi he
  have hp := b_pos.trans_le (hb.trans hu)
  have ht : |((u+1)/u)*discrepancy u| ≤ 16*u^3 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < (u+1)/u)]
    have hw : (u+1)/u ≤ 2*u := by
      rw [div_le_iff₀ hp]
      nlinarith
    refine (mul_le_mul hw he (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  rw [past_identity rh hb hu,abs_mul,abs_of_pos (by positivity : 0 < u^2 * exp (-(u/2)))]
  exact (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add hi ht))
    (by positivity : 0 ≤ u^2 * exp (-(u/2)))).trans_eq (by ring)

theorem past_rate (rh : RiemannHypothesis) {s : ℝ} (hs : log 3 ≤ s) :
    (fun u ↦ X u - weightedY s u) =O[atTop] (fun u : ℝ ↦ u^5 * exp (-(u/2))) := by
  refine IsBigO.of_bound 25 ?_
  filter_upwards [past_bound rh hs,eventually_gt_atTop (0:ℝ)] with u h hu
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity : 0 ≤ u^5 * exp (-(u/2))),← mul_assoc]
  exact h

end
end MathPapers.AbelNicolas
