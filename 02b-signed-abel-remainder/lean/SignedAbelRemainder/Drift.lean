module

public import SignedAbelRemainder.Primitive
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The elementary drift at and below the logarithmic threshold -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

/-- Integral of the weight alone. -/
def J (r : ℝ) : ℝ → ℝ := prim (wt r)

theorem J_eval (r : ℝ) {u : ℝ} (hu : b ≤ u) :
    J r u = if r = 1 then log (u/b) else (u^(1-r) - b^(1-r))/(1-r) := by
  have hn : (0:ℝ) ∉ [[b,u]] := by
    rw [uIcc_of_le hu]
    exact fun h ↦ b_pos.not_ge h.1
  unfold J prim wt
  split
  · subst r
    simp_rw [Real.rpow_neg_one,← one_div]
    exact integral_one_div hn
  · have hne : r ≠ 1 := by assumption
    rw [integral_rpow (Or.inr ⟨fun h ↦ hne (neg_injective h),hn⟩), show -r+1 = 1-r by ring]

lemma J_scale {a : ℝ} (ha : 0 < a) (r : ℝ) : J r =O[atTop] scale a r := by
  refine prim_bound ha (fun _ hu ↦ (wt_cont r b_pos hu).intervalIntegrable) ?_
  apply IsBigO.of_bound'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
  rw [Real.norm_of_nonneg (wt_pos r hv).le,Real.norm_of_nonneg (scale_pos a r hv).le]
  exact le_mul_of_one_le_left (wt_pos r hv).le (one_le_exp (by positivity))

private lemma weighted_limit {f g : ℝ → ℝ} (hc : Continuous f) {r : ℝ}
    (h : (fun t ↦ f t * wt r t) =O[atTop] g) (hg : IntegrableOn g (Ioi b)) :
    ∃ c : ℝ, Tendsto (weighted r f) atTop (𝓝 c) := by
  have hf : StronglyMeasurableAtFilter (fun t ↦ f t * wt r t) atTop volume := by
    have hm : Measurable (fun t ↦ f t * wt r t) := by
      unfold wt
      exact hc.measurable.mul (by fun_prop)
    exact hm.stronglyMeasurable.stronglyMeasurableAtFilter
  have hgi : IntegrableAtFilter g atTop volume := ⟨Ioi b,Ioi_mem_atTop _,hg⟩
  obtain ⟨x,hx⟩ := integrableAtFilter_atTop_iff.mp (h.integrableAtFilter hf hgi)
  have he : IntegrableOn (fun t ↦ f t * wt r t) (Ioi b) := by
    have h0 : b ≤ max b x := le_max_left _ _
    rw [← Ioc_union_Ioi_eq_Ioi h0]
    refine IntegrableOn.union ((intervalIntegrable_iff_integrableOn_Ioc_of_le h0).mp ?_)
      (hx.mono_set (fun _ h' ↦ (le_max_right b x).trans (le_of_lt h')))
    exact (hc.continuousOn.mul (wt_cont r b_pos h0)).intervalIntegrable
  exact ⟨_,intervalIntegral_tendsto_integral_Ioi b he tendsto_id⟩

lemma elementary_decay (rh : RiemannHypothesis) {j : ℕ} (hj : 0 < j) :
    (fun v ↦ remainder j v + L) =O[atTop] (fun v ↦ exp (-speed j * v)) := by
  have ht : Tendsto (fun v ↦ speed j*v) atTop atTop :=
    tendsto_id.const_mul_atTop (speed_pos hj)
  refine IsBigO.of_bound (|(logDeriv riemannZeta (-1)).re| + 1) ?_
  filter_upwards [ht.eventually (eventually_ge_atTop b)] with v hv
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le,neg_mul,exp_neg,← div_eq_mul_inv]
  exact Q_bound rh hv

/-- Subtracting the explicit drift even leaves a convergent error. -/
theorem corrected_limit (rh : RiemannHypothesis) {r : ℝ} (hr : 0 < r)
    {j : ℕ} (hj : 0 < j) :
    ∃ c : ℝ, Tendsto (fun u ↦ psiIntegral r j u - I r j u + Z r j u + L * J r u)
      atTop (𝓝 c) := by
  have he := elementary_decay rh hj
  have ht : Tendsto (fun v ↦ exp (-speed j * v)) atTop (𝓝 0) := by
    simp_rw [neg_mul]
    exact tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (speed_pos hj))
  have hq : Tendsto (remainder j) atTop (𝓝 (-L)) := by
    simpa using (he.trans_tendsto ht).sub_const L
  have hw : Tendsto (wt r) atTop (𝓝 0) := tendsto_rpow_neg_atTop hr
  have hw1 := isBigO_const_of_tendsto hw (one_ne_zero : (1:ℝ) ≠ 0)
  have hq1 := isBigO_const_of_tendsto hq (one_ne_zero : (1:ℝ) ≠ 0)
  have h1 : (fun t ↦ remainder j t * wt (r+1) t) =O[atTop] wt (r+1) := by
    simpa only [one_mul] using hq1.mul (isBigO_refl (wt (r+1)) atTop)
  obtain ⟨c,hc⟩ := weighted_limit (remainder_cont rh j) h1
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(r+1) < -1) b_pos)
  have h2 : (fun t ↦ (remainder j t + L) * wt r t) =O[atTop]
      (fun t ↦ exp (-speed j*t)) := by simpa only [mul_one] using he.mul hw1
  obtain ⟨d,hd⟩ := weighted_limit (f := fun t ↦ remainder j t + L)
    ((remainder_cont rh j).add continuous_const) h2
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (speed_pos hj)) b)
  refine ⟨_,((((hq.mul hw).sub_const (remainder j b * wt r b)).add
    (hc.const_mul r)).const_mul (j:ℝ) |>.add hd).congr' ?_⟩
  filter_upwards [eventually_ge_atTop b] with u hu
  have hsum : weighted r (fun v ↦ remainder j v + L) u =
      weighted r (remainder j) u + L * J r u := by
    unfold weighted prim J
    simp_rw [add_mul]
    rw [intervalIntegral.integral_add ((remainder_local rh j).mul_wt r u hu)
      ((wt_cont r b_pos hu).intervalIntegrable.const_mul L),intervalIntegral.integral_const_mul]
    rfl
  rw [psi_transfer rh r hj hu,hsum]
  unfold action
  ring

theorem single_scale (rh : RiemannHypothesis) {r : ℝ} (hr : 0 < r)
    {j : ℕ} (hj : 0 < j) {a : ℝ} (ha : 0 < a) :
    (fun u ↦ psiIntegral r j u - I r j u + Z r j u) =O[atTop] scale a r := by
  obtain ⟨c,hc⟩ := corrected_limit rh hr hj
  have h := (isBigO_const_of_tendsto hc (one_ne_zero : (1:ℝ) ≠ 0)).trans
    (const_scale ha r 1)
  simpa only [add_sub_cancel_right] using h.sub ((J_scale ha r).const_mul_left L)

end
end MathPapers.SignedAbel
