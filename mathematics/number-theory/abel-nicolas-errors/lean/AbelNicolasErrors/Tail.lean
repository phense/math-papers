-- SPDX-License-Identifier: CC-BY-4.0
module

public import AbelNicolasErrors.Arithmetic
public import AbelNicolasErrors.Kernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # An exact weighted integral of the arithmetic Abel remainder -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval ComplexConjugate
namespace MathPapers.AbelNicolas
noncomputable section

open SignedAbel
open VonKochPrimeError PaperLib.EulerProduct

-- The right derivative calculation follows an earlier argument of Peter Hense.
-- We integrate it exactly before estimating the error, as in Section 4.2.
def J (x : ℝ) := mertensThetaTail x + (log x + 1) / x * defect x

private lemma right_tail {x : ℝ} (hx : 2 ≤ x) :
    HasDerivWithinAt mertensThetaTail
      (0 - (Chebyshev.theta x - x) * ((log x + 1) / (x ^ 2 * log x ^ 2))) (Ici x) x := by
  let g := fun t : ℝ ↦ (Chebyshev.theta x - t) * ((log t + 1) / (t ^ 2 * log t ^ 2))
  have hp : 0 < x := by linarith
  have hl := log_pos (show 1 < x by linarith)
  have hc : ContinuousAt g x := by unfold g; fun_prop (disch := positivity)
  have hm : StronglyMeasurableAtFilter g (𝓝 x) volume := by
    have hg : Measurable g := by unfold g; fun_prop
    exact hg.stronglyMeasurable.stronglyMeasurableAtFilter
  have h := intervalIntegral.integral_hasDerivAt_right
    (IntervalIntegrable.refl (a := x) (f := g) (μ := volume)) hm hc
  refine ((hasDerivAt_const x (mertensThetaTail x)).sub h).hasDerivWithinAt.congr_of_eventuallyEq
    ?_ (by simp)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (Nat.lt_floor_add_one x))] with y hy hy'
  have hxy : x ≤ y := hy
  rw [mertensThetaTail_eq_sub_intervalIntegral hx hxy, Pi.sub_apply]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hxy] at ht
  have hfl : ⌊t⌋₊ = ⌊x⌋₊ := (Nat.floor_eq_iff (hp.le.trans ht.1)).mpr
    ⟨(Nat.floor_le hp.le).trans ht.1, ht.2.trans_lt hy'⟩
  simp [g, Chebyshev.theta_eq_sum_Icc, hfl]

lemma right_J {x : ℝ} (hx : 2 ≤ x) :
    HasDerivWithinAt J (-(log x * defect x) / x^2) (Ici x) x := by
  have hp : 0 < x := by linarith
  have hl := log_pos (show 1 < x by linarith)
  have hw := ((Real.hasDerivAt_log hp.ne').add_const 1).div (hasDerivAt_id' x) hp.ne'
  refine ((right_tail hx).add (hw.hasDerivWithinAt.mul (right_defect hx))).congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp
  ring

lemma continuous_J {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ContinuousOn J (Icc a b) := by
  have h := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_theta_sub_div_mul_log_sq (ha.trans hab)) left_mem_uIcc
  rw [uIcc_of_le (ha.trans hab)] at h
  have hd : ContinuousOn defect (Icc a b) := by
    refine ((continuousOn_const (c := 2 / log 2)).add (h.mono (Icc_subset_Icc_left ha))).congr ?_
    exact fun t ht ↦ defect_eq (ha.trans ht.1)
  have hp : ∀ t ∈ Icc a b, id t ≠ 0 := fun t ht ↦ by change t ≠ 0; linarith [ht.1]
  exact (continuousOn_mertensThetaTail.mono (show Icc a b ⊆ Ici 2 from fun _ ht ↦ ha.trans ht.1)).add
    ((((continuousOn_id.log hp).add continuousOn_const).div continuousOn_id hp).mul hd)

/-- The arithmetic approximation keeps the endpoint and the weight u/(u+t). -/
def weightedX (u : ℝ) : ℝ :=
  (1 + 1/u) * (X u - 2) -
    (∫ t in Ioi (0:ℝ), kernel t * (u / (u+t) * (X (u+t) - 2))) - 2

lemma X_continuousAt (rh : RiemannHypothesis) {u : ℝ} (hu : b < u) :
    ContinuousAt X u :=
  (X_cont rh (hu.le.trans (le_add_of_nonneg_right zero_le_one))).continuousAt
    (Icc_mem_nhds hu (by linarith : u < u+1))

lemma future_X_cont (rh : RiemannHypothesis) {u : ℝ} (hu : b < u) :
    ContinuousOn (fun t ↦ X (u+t)) (Ici (0:ℝ)) := by
  intro t ht
  exact ((X_continuousAt rh (hu.trans_le (le_add_of_nonneg_right ht))).comp
    (continuousAt_const.add continuousAt_id)).continuousWithinAt

lemma weight_cont (rh : RiemannHypothesis) {u : ℝ} (hu : b < u) :
    ContinuousOn (fun t ↦ u / (u+t) * (X (u+t) - 2)) (Ici (0:ℝ)) := by
  have hp := b_pos.trans hu
  exact (continuousOn_const.div (continuousOn_const.add continuousOn_id)
    (fun t ht ↦ (add_pos_of_pos_of_nonneg hp ht).ne')).mul
      ((future_X_cont rh hu).sub continuousOn_const)

/-- The eventual bound controls the tail. Continuity supplies the missing
bound between log 2 and the start of that tail. -/
lemma X_bounded (rh : RiemannHypothesis) : ∃ M : ℝ, ∀ v ≥ b, |X v - 2| ≤ M := by
  obtain ⟨U,hU⟩ := eventually_atTop.1 ((eventually_ge_atTop b).and (X_bound rh))
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((X_cont rh (hU U le_rfl).1).sub (continuousOn_const (c := (2:ℝ))))
  refine ⟨max C 4,fun v hv ↦ ?_⟩
  rcases le_total v U with h|h
  · simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hC v ⟨hv,h⟩).trans (le_max_left C 4)
  · exact (hU v h).2.trans (le_max_right C 4)

theorem weight_int (rh : RiemannHypothesis) {u : ℝ} (hu : b < u) :
    IntegrableOn (fun t ↦ kernel t * (u / (u+t) * (X (u+t) - 2))) (Ioi (0:ℝ)) := by
  have hp := b_pos.trans hu
  obtain ⟨M,hM⟩ := X_bounded rh
  refine integrable_bounded_kernel
    (((weight_cont rh hu).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (M := M) ?_
  intro t ht
  have ht0 : 0 < t := ht
  rw [abs_mul,abs_of_pos (by positivity : 0 < u/(u+t))]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (by positivity)).mpr
    (le_add_of_nonneg_right ht0.le))).trans (hM _ (hu.le.trans (le_add_of_nonneg_right ht0.le)))

lemma exp_split (u : ℝ) : exp u = exp (u/2) * exp (u/2) := by
  rw [← exp_add,add_halves]

lemma endpoint_eq {u : ℝ} (hu : 0 < u) :
    exp (u/2) * u * J (exp u) = exp (u/2) * u * mertensThetaTail (exp u) +
      (1+1/u) * (X u - 2) := by
  rw [J,log_exp,X,add_sub_cancel_right]
  generalize defect (exp u) = D'
  generalize mertensThetaTail (exp u) = H'
  rw [exp_split u]
  field_simp

lemma J_limit (rh : RiemannHypothesis) : Tendsto (fun u ↦ J (exp u)) atTop (𝓝 0) := by
  have h : Tendsto (fun u ↦ J (exp u) - mertensThetaTail (exp u)) atTop (𝓝 0) := by
    have hb : Tendsto (fun u : ℝ ↦ 8 * u⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (8:ℝ)
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop (1:ℝ),X_bound rh] with u hu hz
    have hu0 : 0 < u := by linarith
    have hw : 1+1/u ≤ 2 := by linarith [(div_le_one hu0).mpr hu]
    have he := endpoint_eq hu0
    have hx : |(1+1/u) * (X u-2)| ≤ 8 := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < 1+1/u)]
      exact (mul_le_mul hw hz (abs_nonneg _) (by norm_num)).trans (by norm_num)
    rw [show (1+1/u) * (X u-2) = exp (u/2)*u*(J (exp u)-mertensThetaTail (exp u)) by
      rw [mul_sub]; linarith,abs_mul,abs_of_pos (by positivity : 0 < exp (u/2)*u)] at hx
    rw [Real.norm_eq_abs,← div_eq_mul_inv,le_div_iff₀ hu0]
    have h1 := one_le_exp (show 0 ≤ u/2 by positivity)
    have hm := mul_le_mul_of_nonneg_right h1
      (show 0 ≤ u * |J (exp u)-mertensThetaTail (exp u)| by positivity)
    linarith
  have ht := h.add (tendsto_mertensThetaTail_atTop.comp tendsto_exp_atTop)
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using ht

private lemma shifted_derivative {u t : ℝ} (hu : b < u) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ -(exp (u/2)*u) * J (exp (u+s)))
      (kernel t * (u / (u+t) * (X (u+t) - 2))) (Ioi t) t := by
  have hp := b_pos.trans hu
  have hv : 0 < u+t := by positivity
  have hx : 2 ≤ exp (u+t) :=
    (log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mp (hu.le.trans (le_add_of_nonneg_right ht))
  have hd : HasDerivAt (fun s ↦ exp (u+s)) (exp (u+t)) t := by
    simpa using ((hasDerivAt_id' t).const_add u).exp
  have hm : MapsTo (fun s ↦ exp (u+s)) (Ioi t) (Ici (exp (u+t))) :=
    fun s hs ↦ exp_monotone (add_le_add_right (le_of_lt hs) u)
  refine (((right_J hx).comp t hd.hasDerivWithinAt hm).const_mul
    (-(exp (u/2)*u))).congr_deriv ?_
  rw [X,add_sub_cancel_right,log_exp]
  have he : kernel t * exp ((u+t)/2) = exp (u/2) := by
    rw [kernel,← exp_add]
    ring_nf
  generalize defect (exp (u+t)) = D'
  rw [← he,exp_split (u+t)]
  field_simp

lemma weighted_finite (rh : RiemannHypothesis) {u L : ℝ} (hu : b < u) (hL : 0 ≤ L) :
    (∫ t in (0:ℝ)..L, kernel t * (u / (u+t) * (X (u+t) - 2))) =
      exp (u/2)*u * J (exp u) - exp (u/2)*u * J (exp (u+L)) := by
  have hx : 2 ≤ exp u := (log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mp hu.le
  have hj : ContinuousOn (fun s ↦ J (exp (u+s))) (Icc 0 L) :=
    (continuous_J hx (exp_monotone (le_add_of_nonneg_right hL))).comp
      (by fun_prop : ContinuousOn (fun s ↦ exp (u+s)) (Icc 0 L))
      (fun s hs ↦ ⟨exp_monotone (le_add_of_nonneg_right hs.1),
        exp_monotone (add_le_add_right hs.2 u)⟩)
  have hc := (kernel_cont.continuousOn.mul (weight_cont rh hu)).mono
    (show Icc 0 L ⊆ Ici 0 from Icc_subset_Ici_self)
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hL
    (continuousOn_const.mul hj) (fun t ht ↦ shifted_derivative hu ht.1.le)
    (hc.intervalIntegrable_of_Icc hL)]
  simp only [Pi.mul_apply,add_zero]
  ring

theorem weighted_integral (rh : RiemannHypothesis) {u : ℝ} (hu : b < u) :
    (∫ t in Ioi (0:ℝ), kernel t * (u / (u+t) * (X (u+t) - 2))) =
      exp (u/2)*u * J (exp u) := by
  have h := (J_limit rh).comp (tendsto_atTop_add_const_left _ u tendsto_id)
  have ht := tendsto_const_nhds (x := exp (u/2)*u * J (exp u)) |>.sub
    (h.const_mul (exp (u/2)*u))
  rw [mul_zero,sub_zero] at ht
  refine tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi 0 (weight_int rh hu) tendsto_id) (ht.congr' ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
  exact (weighted_finite rh hu hL).symm

theorem weighted_identity (rh : RiemannHypothesis) {u : ℝ} (hu : b < u) :
    Y u - weightedX u =
      exp (u/2) * u * (modifiedMertensRem (exp u) + mertensThetaTail (exp u)) := by
  rw [weightedX,weighted_integral rh hu,endpoint_eq (b_pos.trans hu),Y]
  ring

end
end MathPapers.AbelNicolas
