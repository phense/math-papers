-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Profile
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# Decay from exclusion at a variable scale

Hold t fixed and let the order grow. The point t/N eventually misses the
windows with parameter t/2, so the very same complementary bound controls F.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter Topology MeasureTheory Set

private theorem fixed_away {t : ℝ} (ht : 2 ≤ t) {N : ℕ} (hN : t^2 + t ≤ N) :
    Away N (t/2) (t/N) := by
  have hn : (0 : ℝ) < N := by nlinarith
  intro a q hq _ _ hqt
  right
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rw [← mul_div_assoc, div_sub' hn.ne', abs_div, abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Nat.cast_zero, mul_zero, sub_zero]
    exact (show t / 2 ≤ (q : ℝ) * t by nlinarith).trans (le_abs_self _)
  · have har : (1 : ℝ) ≤ a := by exact_mod_cast ha
    refine le_trans ?_ (neg_le_abs _)
    nlinarith [mul_le_mul_of_nonneg_left har hn.le]

theorem Control.profile_decay (b : Control) {t : ℝ} (ht : 2 ≤ t) :
    |F t| ≤ (17 * b.C / saving 2) * saving t := by
  have ht0 : 0 ≤ t := by linarith
  have he : (17 * b.C / saving 2) * saving t = 17 * b.C * saving (t / 2) := by
    rw [saving, saving, saving, Real.div_rpow ht0 (by norm_num)]
    ring
  rw [he]
  refine le_of_tendsto (profile_limit ht0).abs ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (t^2+t))] with N hn
  change t^2 + t ≤ (N : ℝ) at hn
  have hp : (0 : ℝ) < N := by nlinarith
  exact b.minor (by linarith : 1 ≤ t/2) (by nlinarith) (by nlinarith)
    ⟨by positivity, div_le_one_of_le₀ (by nlinarith) hp.le⟩ (fixed_away ht hn)

theorem fourth_nonneg (x : ℝ) : 0 ≤ x ^ 4 := by positivity

def I : ℝ := ∫ t in Ioi (0 : ℝ), F t ^ 4

theorem Control.fourth_decay (b : Control) {t : ℝ} (ht : 2 ≤ t) :
    F t ^ 4 ≤ (17 * b.C / saving 2)^4 * t ^ (-(16/15 : ℝ)) := by
  have ht0 : 0 ≤ t := by linarith
  have hh := pow_le_pow_left₀ (abs_nonneg _) (b.profile_decay ht) 4
  rwa [← abs_pow, abs_of_nonneg (fourth_nonneg _), mul_pow, show saving t = t ^ (-(4/15 : ℝ)) from rfl,
    ← Real.rpow_mul_natCast ht0, show -(4/15 : ℝ) * (4 : ℕ) = -(16/15) by norm_num] at hh

theorem Control.integrable (b : Control) : IntegrableOn (fun t ↦ F t ^ 4) (Ioi (0 : ℝ)) := by
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2), integrableOn_union]
  refine ⟨((continuous_F.pow 4).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self, ?_⟩
  have he := (integrableOn_Ioi_rpow_of_lt (by norm_num : -(16/15 : ℝ) < -1)
    (by norm_num : (0 : ℝ) < 2)).const_mul ((17 * b.C / saving 2)^4)
  refine he.mono' (continuous_F.pow 4).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi ?_)
  intro t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (fourth_nonneg _)]
  exact b.fourth_decay (le_of_lt ht)

theorem profile_integrable_of_rh (rh : RiemannHypothesis) :
    IntegrableOn (fun t ↦ F t ^ 4) (Ioi (0 : ℝ)) := by
  obtain ⟨b⟩ := control_of_rh rh
  exact b.integrable

theorem Control.profile_tail (b : Control) {T : ℝ} (ht : 2 ≤ T) :
    (∫ t in Ioi T, F t ^ 4) ≤ 15 * (17 * b.C / saving 2)^4 * T ^ (-(1/15 : ℝ)) := by
  have hp : 0 < T := by linarith
  have he : -(16/15 : ℝ) < -1 := by norm_num
  have hi := b.integrable.mono_set (Ioi_subset_Ioi hp.le)
  calc
    _ ≤ ∫ t in Ioi T, (17 * b.C / saving 2)^4 * t ^ (-(16/15 : ℝ)) :=
      setIntegral_mono_on hi ((integrableOn_Ioi_rpow_of_lt he hp).const_mul _) measurableSet_Ioi
        fun t ht' ↦ b.fourth_decay (ht.trans (le_of_lt ht'))
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt he hp,
        show -(16/15 : ℝ) + 1 = -(1/15) by norm_num]
      ring

theorem profile_pos_of_integrable (hi : IntegrableOn (fun t ↦ F t ^ 4) (Ioi (0 : ℝ))) :
    0 < I := by
  unfold I
  apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x ↦ fourth_nonneg (F x))
    hi).mpr
  have he : Ioo (0 : ℝ) 1 ⊆ Function.support (fun x ↦ F x ^ 4) ∩ Ioi 0 := by
    intro x hx
    refine ⟨?_,hx.1⟩
    change F x ^ 4 ≠ 0
    rw [profile_initial hx.2]
    exact pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr (by positivity)) hx.1.ne')
  exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; norm_num) (measure_mono he)

theorem profile_pos_of_rh (rh : RiemannHypothesis) : 0 < I :=
  profile_pos_of_integrable (profile_integrable_of_rh rh)

theorem Control.profile_integral_limit (b : Control) :
    Tendsto (fun N ↦ ∫ t in (0 : ℝ)..H N, F t ^ 4) atTop (𝓝 I) :=
  intervalIntegral_tendsto_integral_Ioi 0 b.integrable H_tendsto

end FareyFourthMoment
