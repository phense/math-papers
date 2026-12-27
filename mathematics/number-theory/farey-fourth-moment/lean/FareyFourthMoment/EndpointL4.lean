-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Tight
public import FareyFourthMoment.Decay
import Mathlib.Tactic

/-!
# Profile integrability from a uniform bound on the fourth moments

The endpoint error on 0 ≤ t ≤ H has fourth integral at most 10^4 / H^15.
This avoids any pointwise decay assumption on the limiting profile.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter MeasureTheory Set Topology

private theorem dilate_integrable {N : ℕ} (hN : 1 ≤ N) :
    IntegrableOn (fun t ↦ U N (t/N) ^ 4) (Ioc (0 : ℝ) (H N)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : IntegrableOn (fun _ : ℝ ↦ (2 * (Rat.fareyCard N : ℝ) / N)^4)
      (Ioc (0 : ℝ) (H N)) := integrableOn_const (by simp)
  have hm : Measurable (U N) := (SecondMoment.measurable_fareyDiscrepancy N).div_const _
  refine hc.mono' ((hm.comp (measurable_id.div_const (N : ℝ))).pow_const 4).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [U, abs_div, abs_of_pos hn]
  refine div_le_div_of_nonneg_right ((SecondMoment.abs_fareyDiscrepancy_le _ _).trans ?_) hn.le
  have ht0 : 0 ≤ t/N := div_nonneg ht.1.le hn.le
  have ht1 := div_le_one_of_le₀ (ht.2.trans (H_le hN)) hn.le
  rw [abs_of_nonneg ht0]
  nlinarith [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) (Rat.fareyCard N)) ht1]

theorem dilate_bound {N : ℕ} (hN : 1 ≤ N) :
    (∫ t in Ioc (0 : ℝ) (H N), U N (t/N) ^ 4) ≤ mass N (fun _ ↦ 1) (Icc 0 1) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hp := H_pos hN
  rw [mass_scaled]
  simp only [one_mul]
  have hu : IntegrableOn (fun x ↦ U N x ^ 4) (Icc 0 1) := by
    simpa only [one_mul] using weighted_integrable N (g := fun _ ↦ 1) continuousOn_const
  have hsub : Ioc (0 : ℝ) (H N/N) ⊆ Icc 0 1 := fun _ h ↦
    ⟨h.1.le,h.2.trans (div_le_one_of_le₀ (H_le hN) hn.le)⟩
  rw [← intervalIntegral.integral_of_le hp.le,
    intervalIntegral.integral_comp_div (fun x ↦ U N x ^ 4) hn.ne', zero_div, smul_eq_mul,
    intervalIntegral.integral_of_le (by positivity)]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hu
    (Eventually.of_forall fun _ ↦ fourth_nonneg _) (Eventually.of_forall hsub)) hn.le

theorem profile_integrable_of_bounded {K : ℝ}
    (hK : ∀ᶠ N in atTop, mass N (fun _ ↦ 1) (Icc 0 1) ≤ K) :
    IntegrableOn (fun t ↦ F t ^ 4) (Ioi (0 : ℝ)) := by
  have hi (N : ℕ) : IntegrableOn (fun t ↦ F t ^ 4) (Ioc (0 : ℝ) (H N)) :=
    (continuous_F.pow 4).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
    (8 * (K + 10^4)) 0 hi H_tendsto ?_
  filter_upwards [eventually_ge_atTop 1,hK] with N hN hk
  have hp := H_pos hN
  have hc : IntegrableOn (fun _ : ℝ ↦ (10 / H N ^ 4)^4) (Ioc 0 (H N)) :=
    integrableOn_const (by simp)
  rw [intervalIntegral.integral_of_le hp.le]
  simp only [Real.norm_eq_abs, abs_of_nonneg (fourth_nonneg _)]
  calc
    _ ≤ ∫ t in Ioc (0 : ℝ) (H N), 8 * (U N (t/N)^4 + (10 / H N^4)^4) := by
      refine setIntegral_mono_on (hi N) (((dilate_integrable hN).add hc).const_mul _)
        measurableSet_Ioc fun t ht ↦ ?_
      have he := zero_arc hN (Ioc_subset_Icc_self ht)
      rw [abs_sub_comm] at he
      have hv := pow_le_pow_left₀ (abs_nonneg _) he 4
      rw [← abs_pow, abs_of_nonneg (fourth_nonneg _)] at hv
      have hs := two_fourth (U N (t/N)) (F t - U N (t/N))
      rw [add_sub_cancel] at hs
      linarith
    _ ≤ _ := by
      rw [integral_const_mul, integral_add (dilate_integrable hN) hc, setIntegral_const,
        smul_eq_mul, Real.volume_real_Ioc, sub_zero, max_eq_left hp.le]
      have hv : H N * (10 / H N ^ 4)^4 ≤ 10^4 := by
        field_simp
        nlinarith [one_le_pow₀ (H_ge hN) (n := 15)]
      exact mul_le_mul_of_nonneg_left (add_le_add ((dilate_bound hN).trans hk) hv) (by norm_num)

theorem Envelope.profile_integrable (b : Envelope) :
    IntegrableOn (fun t ↦ F t ^ 4) (Ioi (0 : ℝ)) :=
  profile_integrable_of_bounded (K := b.globalBound)
    ((eventually_ge_atTop 1).mono fun _ hn ↦ b.global_bound hn)

theorem profile_integrable_of_cancellation (h : Cancellation) :
    IntegrableOn (fun t ↦ F t ^ 4) (Ioi (0 : ℝ)) := by
  obtain ⟨b⟩ := h
  exact b.profile_integrable

theorem profile_pos_of_cancellation (h : Cancellation) : 0 < I :=
  profile_pos_of_integrable (profile_integrable_of_cancellation h)

end FareyFourthMoment
