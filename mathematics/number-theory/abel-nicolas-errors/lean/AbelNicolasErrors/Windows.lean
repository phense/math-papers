-- SPDX-License-Identifier: CC-BY-4.0
module

public import AbelNicolasErrors.Forward

/-! # Finite observation intervals on the arithmetic half-line -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval ComplexConjugate
namespace MathPapers.AbelNicolas
noncomputable section

open SignedAbel

def window (d L : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  f u - ∫ t in Ioc 0 L, kernel t * f (u + d*t)

lemma split_tail {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hi : IntegrableOn g (Ioi (0:ℝ))) :
    (∫ t in Ioi (0:ℝ), g t) = (∫ t in Ioc 0 L, g t) + ∫ t in Ioi L, g t := by
  have hd : Disjoint (Ioc 0 L) (Ioi L) := disjoint_left.mpr fun _ h h' ↦ h'.not_ge h.2
  rw [← setIntegral_union hd measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set (Ioi_subset_Ioi hL)),Ioc_union_Ioi_eq_Ioi hL]

lemma window_mass {L : ℝ} (hL : 0 ≤ L) :
    (∫ t in Ioc 0 L, kernel t) = 2 - 2*kernel L := by
  have h := split_tail hL (kernel_int 0)
  rw [kernel_mass,kernel_tail] at h
  linarith

theorem constant_loss (d u : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    window d L (fun _ ↦ 1) u - recovery d (fun _ ↦ 1) u = 2*kernel L := by
  simp only [window,recovery,mul_one,window_mass hL,kernel_mass]
  ring

lemma time_in_window {u d L t : ℝ} (hd : |d| ≤ 1) (hl : L ≤ u/2) (ht : t ∈ Ioc 0 L) :
    u/2 ≤ u+d*t := by
  have hdt := mul_le_mul_of_nonneg_right (abs_le.mp hd).1 ht.1.le
  linarith [ht.2]

/-- Subtracting the exact missing tail isolates the error on the observed interval. -/
theorem window_deviation {f F : ℝ → ℝ} {C M u L d : ℝ}
    (hd : |d| ≤ 1) (hL : 0 ≤ L) (hl : L ≤ u/2) (hu : 0 < u) (hC : 0 < C)
    (hf : AEStronglyMeasurable (fun t ↦ f (u+d*t)) (volume.restrict (Ioc 0 L)))
    (hF : Continuous F) (hb : ∀ v, |F v| ≤ M)
    (he : ∀ v ≥ u/2, |f v - F v| ≤ C/v) :
    |window d L f u - recovery d F u -
      (∫ t in Ioi L, kernel t * F (u+d*t))| ≤ 5*C/u := by
  let g (t : ℝ) := kernel t * F (u+d*t)
  let e (t : ℝ) := kernel t * (f (u+d*t) - F (u+d*t))
  have hm : Continuous (fun t ↦ F (u+d*t)) := hF.comp (by fun_prop)
  have hg : IntegrableOn g (Ioi (0:ℝ)) :=
    integrable_bounded_kernel hm.aestronglyMeasurable (M := M) (fun _ _ ↦ hb _)
  have hi := ((kernel_int 0).mono_set (show Ioc 0 L ⊆ Ioi 0 from Ioc_subset_Ioi_self)).mul_const (2*C/u)
  have hbd : ∀ᵐ t ∂volume.restrict (Ioc 0 L), ‖e t‖ ≤ kernel t * (2*C/u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    have h := time_in_window hd hl ht'
    unfold e
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (kernel_pos _)]
    refine mul_le_mul_of_nonneg_left ((he _ h).trans ?_) (kernel_pos _).le
    exact (div_le_div_of_nonneg_left hC.le (half_pos hu) h).trans_eq (by ring)
  have hei : IntegrableOn e (Ioc 0 L) :=
    hi.mono' (kernel_cont.aestronglyMeasurable.mul (hf.sub hm.aestronglyMeasurable)) hbd
  have hew : |∫ t in Ioc 0 L, e t| ≤ 4*C/u := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hi hbd).trans ?_
    rw [integral_mul_const,window_mass hL]
    have h := mul_le_mul_of_nonneg_right (show 2 - 2*kernel L ≤ 2 by
      linarith [kernel_pos L]) (show 0 ≤ 2*C/u by positivity)
    linarith [show 4*C/u = 2*(2*C/u) by ring]
  have hid : window d L f u - recovery d F u =
      f u - F u - (∫ t in Ioc 0 L, e t) + ∫ t in Ioi L, g t := by
    have hfg : (fun t ↦ kernel t * f (u+d*t)) = fun t ↦ e t + g t := by
      funext t
      unfold e g
      ring
    rw [window,recovery,hfg,integral_add hei (hg.mono_set Ioc_subset_Ioi_self),
      split_tail hL hg]
    ring
  rw [hid,add_sub_cancel_right]
  refine (abs_sub ..).trans ((add_le_add (he _ (by linarith : u/2 ≤ u)) hew).trans_eq ?_)
  ring

/-- Pointwise comparison for measured data. Only the finite observed interval
and the complete bounded model occur on the right of the hypotheses. -/
theorem window_bound {f F : ℝ → ℝ} {C M u L d : ℝ}
    (hd : |d| ≤ 1) (hL : 0 ≤ L) (hl : L ≤ u/2) (hu : 0 < u) (hC : 0 < C)
    (hf : AEStronglyMeasurable (fun t ↦ f (u+d*t)) (volume.restrict (Ioc 0 L)))
    (hF : Continuous F) (hb : ∀ v, |F v| ≤ M)
    (he : ∀ v ≥ u/2, |f v - F v| ≤ C/v) :
    |window d L f u - recovery d F u| ≤ 5*C/u + 2*kernel L*M := by
  have hm : Continuous (fun t ↦ F (u+d*t)) := hF.comp (by fun_prop)
  have ht : |∫ t in Ioi L, kernel t * F (u+d*t)| ≤ 2*kernel L*M :=
    bound_kernel hm.aestronglyMeasurable (fun _ _ ↦ hb _)
  have hw := window_deviation hd hL hl hu hC hf hF hb he
  have h := (abs_add_le _ _).trans (add_le_add hw ht)
  simpa only [sub_add_cancel] using h

lemma window_domain : ∀ᶠ u in atTop, 0 ≤ 2*log u ∧ 2*log u ≤ u/2 := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).bound
    (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [eventually_ge_atTop (1:ℝ),h] with u hu ht
  have hl := log_nonneg hu
  rw [rpow_one,Real.norm_of_nonneg hl,Real.norm_of_nonneg (by linarith : 0 ≤ u)] at ht
  constructor <;> linarith

lemma kernel_log {u : ℝ} (hu : 0 < u) : kernel (2*log u) = u⁻¹ := by
  rw [kernel,show -(1/2)*(2*log u) = -log u by ring,exp_neg,exp_log hu]

theorem window_rate {f : ℝ → ℝ} {F : K → ℝ} {d : ℝ} (hd : |d| ≤ 1) (hF : Continuous F)
    (hf : ∀ᶠ u in atTop, AEStronglyMeasurable (fun t ↦ f (u+d*t))
      (volume.restrict (Ioc 0 (2*log u))))
    (he : (fun u ↦ f u - F (orbit u)) =O[atTop] (fun u : ℝ ↦ u⁻¹)) :
    (fun u ↦ window d (2*log u) f u - recovery d (F ∘ orbit) u) =O[atTop]
      (fun u : ℝ ↦ u⁻¹) := by
  obtain ⟨C,hC,U,hU,h⟩ := eventually_abs_div he
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hb (v : ℝ) : |(F ∘ orbit) v| ≤ M := by
    simpa only [Real.norm_eq_abs,Function.comp_apply] using hM (orbit v) (mem_univ _)
  refine IsBigO.of_bound (5*C+2*M) ?_
  filter_upwards [window_domain,hf,eventually_ge_atTop (2*U)] with u hL hm hu
  have hp : 0 < u := by linarith
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (inv_pos.mpr hp).le]
  refine (window_bound hd hL.1 hL.2 hp hC hm (hF.comp orbit_cont) hb
    (fun v hv ↦ h v (by linarith))).trans_eq ?_
  rw [kernel_log hp]
  ring

theorem finite_forward (rh : RiemannHypothesis) :
    (fun u ↦ Y u - window 1 (2*log u) X u) =O[atTop] (fun u : ℝ ↦ u⁻¹) := by
  have hm : ∀ᶠ u in atTop, AEStronglyMeasurable (fun t ↦ X (u+1*t))
      (volume.restrict (Ioc 0 (2*log u))) := by
    filter_upwards [eventually_gt_atTop b] with u hu
    simp only [one_mul]
    exact ((future_X_cont rh hu).mono (show Ioc 0 (2*log u) ⊆ Ici 0 from fun _ ht ↦ ht.1.le)).aestronglyMeasurable measurableSet_Ioc
  have h := window_rate (by norm_num : |(1:ℝ)| ≤ 1) (abel_cont rh) hm (abel_rate rh)
  simp_rw [← fun u ↦ (profile_recovery rh u).1] at h
  simpa only [sub_sub_sub_cancel_right] using (nicolas_rate rh).sub h

theorem finite_inverse (rh : RiemannHypothesis) :
    (fun u ↦ X u - window (-1) (2*log u) Y u) =O[atTop] (fun u : ℝ ↦ u⁻¹) := by
  have hm : ∀ᶠ u in atTop, AEStronglyMeasurable (fun t ↦ Y (u+(-1)*t))
      (volume.restrict (Ioc 0 (2*log u))) := by
    filter_upwards with u
    exact (measurable_Y.comp (by fun_prop : Measurable (fun t : ℝ ↦ u+(-1)*t))).aestronglyMeasurable
  have h := window_rate (by norm_num : |(-1:ℝ)| ≤ 1) (nicolas_cont rh) hm (nicolas_rate rh)
  simp_rw [← fun u ↦ (profile_recovery rh u).2] at h
  simpa only [sub_sub_sub_cancel_right] using (abel_rate rh).sub h

end
end MathPapers.AbelNicolas
