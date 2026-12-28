-- SPDX-License-Identifier: CC-BY-4.0
module

public import AbelNicolasErrors.Remainder
public import AbelNicolasErrors.Profiles

/-! # Transfer to the fixed kernel and propagation of the inverse-logarithmic error -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval ComplexConjugate
namespace MathPapers.AbelNicolas
noncomputable section

open SignedAbel

lemma eventually_abs_div {f : ℝ → ℝ} (h : f =O[atTop] (fun u : ℝ ↦ u⁻¹)) :
    ∃ C > 0, ∃ U > 0, ∀ u ≥ U, |f u| ≤ C / u := by
  obtain ⟨C,hC,hb⟩ := h.exists_pos
  obtain ⟨U,hU⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and hb.bound)
  refine ⟨C,hC,U,(hU U le_rfl).1,fun u hu ↦ ?_⟩
  have hp := (hU u hu).1
  simpa only [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),div_eq_mul_inv] using (hU u hu).2

lemma future_centered_int (rh : RiemannHypothesis) {u : ℝ} (hu : b < u) :
    IntegrableOn (fun t ↦ kernel t * (X (u+t)-2)) (Ioi (0:ℝ)) := by
  obtain ⟨M,hM⟩ := X_bounded rh
  exact integrable_bounded_kernel
    ((((future_X_cont rh hu).sub continuousOn_const).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi) (M := M) (fun _ ht ↦ hM _ (hu.le.trans (le_add_of_nonneg_right ht.le)))

theorem future_X_int (rh : RiemannHypothesis) {u : ℝ} (hu : b < u) :
    IntegrableOn (fun t ↦ kernel t * X (u+t)) (Ioi (0:ℝ)) := by
  convert (future_centered_int rh hu).add ((kernel_int 0).mul_const 2) using 1
  funext t
  simp only [Pi.add_apply, mul_sub, sub_add_cancel]

lemma recovery_centered (rh : RiemannHypothesis) {u : ℝ} (hu : b < u) :
    recovery 1 X u = (X u - 2) - (∫ t in Ioi (0:ℝ), kernel t * (X (u+t)-2)) - 2 := by
  simp only [recovery,one_mul,mul_sub]
  rw [integral_sub (future_X_int rh hu) ((kernel_int 0).mul_const 2),
    integral_mul_const,kernel_mass]
  ring

lemma weight_difference (rh : RiemannHypothesis) {u : ℝ} (hu : b < u)
    (hz : ∀ v ≥ u, |X v - 2| ≤ 4) :
    |weightedX u - recovery 1 X u| ≤ 20/u := by
  have hp := b_pos.trans hu
  let g (t : ℝ) := kernel t * (X (u+t) - 2)
  let h (t : ℝ) := kernel t * (u / (u+t) * (X (u+t) - 2))
  have hi : |∫ t in Ioi (0:ℝ), (g t - h t)| ≤ 16/u := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (kernel_first_int.mul_const (4/u)) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hid : g t - h t = t * kernel t * ((X (u+t)-2)/(u+t)) := by
        unfold g h
        field_simp
        ring
      rw [hid,Real.norm_eq_abs,abs_mul,abs_of_pos (mul_pos ht0 (kernel_pos _)),abs_div,
        abs_of_pos (show 0 < u+t by positivity)]
      exact mul_le_mul_of_nonneg_left
        (div_le_div₀ (by norm_num) (hz _ (le_add_of_nonneg_right ht0.le)) hp
          (le_add_of_nonneg_right ht0.le)) (mul_pos ht0 (kernel_pos _)).le
    · rw [integral_mul_const,kernel_moment]
      ring
  rw [integral_sub (future_centered_int rh hu) (weight_int rh hu)] at hi
  have he : |(X u - 2) / u| ≤ 4/u := by
    rw [abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (hz u le_rfl) hp.le
  rw [weightedX,recovery_centered rh hu,abs_le]
  constructor <;> linarith [abs_le.mp hi,abs_le.mp he,
    show (1+1/u)*(X u-2) = X u-2+(X u-2)/u by ring,
    show 20/u = 16/u + 4/u by ring]

lemma small_exponential :
    (fun u : ℝ ↦ u^4 * exp (-(u/2))) =o[atTop] (fun u ↦ u⁻¹) := by
  apply (isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu he
    exact ((inv_pos.mpr hu).ne' he).elim)).mpr
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 5 (1/2) (by norm_num)).congr' ?_
  filter_upwards with u
  rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,rpow_natCast,div_inv_eq_mul]
  ring_nf

theorem forward_rate (rh : RiemannHypothesis) :
    (fun u ↦ Y u - recovery 1 X u) =O[atTop] (fun u : ℝ ↦ u⁻¹) := by
  have hw : (fun u ↦ weightedX u - recovery 1 X u) =O[atTop] (fun u : ℝ ↦ u⁻¹) := by
    obtain ⟨U,hU⟩ := eventually_atTop.1 (X_bound rh)
    refine IsBigO.of_bound 20 ?_
    filter_upwards [eventually_gt_atTop b,eventually_ge_atTop U] with u hu h
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (inv_pos.mpr (b_pos.trans hu)).le,
      ← div_eq_mul_inv]
    exact weight_difference rh hu (fun v hv ↦ hU v (h.trans hv))
  simpa only [sub_add_sub_cancel] using ((weighted_rate rh).trans small_exponential.isBigO).add hw

/-- At most three times the future error constant. -/
theorem forward_stability (rh : RiemannHypothesis) {u C : ℝ} (hu : b < u) (hC : 0 < C)
    (h : ∀ v ≥ u, |X v - abel (orbit v)| ≤ C/v) :
    |recovery 1 X u - nicolas (orbit u)| ≤ 3*C/u := by
  have hp := b_pos.trans hu
  have hc := (abel_cont rh).comp orbit_cont
  have hm : ContinuousOn (fun t ↦ X (u+t) - abel (orbit (u+t))) (Ioi (0:ℝ)) :=
    ((future_X_cont rh hu).mono Ioi_subset_Ici_self).sub
      (hc.comp (continuous_const.add continuous_id')).continuousOn
  have hb := bound_kernel (hm.aestronglyMeasurable measurableSet_Ioi) (M := C/u)
    (fun t ht ↦ (h _ (le_add_of_nonneg_right ht.le)).trans
      (div_le_div_of_nonneg_left hC.le hp (le_add_of_nonneg_right ht.le)))
  have hi : IntegrableOn (fun t ↦ kernel t * abel (orbit (u+t))) (Ioi (0:ℝ)) :=
    integrable_bounded_kernel (hc.comp
      ((continuous_const (y := u)).add continuous_id')).aestronglyMeasurable
      (M := 1) (fun t _ ↦ abel_bound rh _)
  simp_rw [mul_sub] at hb
  rw [integral_sub (future_X_int rh hu) hi,show kernel 0 = 1 by simp [kernel] ] at hb
  rw [(profile_recovery rh u).1]
  simp only [recovery,Function.comp_apply,one_mul]
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hb,abs_le.mp (h u le_rfl),show 3*C/u = 3*(C/u) by ring]

theorem nicolas_rate (rh : RiemannHypothesis) :
    (fun u ↦ Y u - nicolas (orbit u)) =O[atTop] (fun u : ℝ ↦ u⁻¹) := by
  obtain ⟨C,hC,U,_,he⟩ := eventually_abs_div (abel_rate rh)
  have ht : (fun u ↦ recovery 1 X u - nicolas (orbit u)) =O[atTop] (fun u : ℝ ↦ u⁻¹) := by
    refine IsBigO.of_bound (3*C) ?_
    filter_upwards [eventually_gt_atTop b,eventually_ge_atTop U] with u hu hU
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (inv_pos.mpr (b_pos.trans hu)).le,
      ← div_eq_mul_inv]
    exact forward_stability rh hu hC (fun v h ↦ he v (hU.trans h))
  simpa only [sub_add_sub_cancel] using (forward_rate rh).add ht

end
end MathPapers.AbelNicolas
