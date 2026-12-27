-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Omission
public import FareyFourthMoment.Sharp
import Mathlib.Tactic

/-!
# Uniform mass after multiplying each half arc by its own fifth power of q

This gives relative errors even on a single cell with a growing denominator.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter MeasureTheory Topology Set

def rescaled (N : ℕ) (i : Index) (t : ℝ) := (i.1 : ℝ) * U N (point N i t)

theorem rescaled_cell {N : ℕ} (hN : 1 ≤ N) {i : Index} (hi : i ∈ windows N) :
    (i.1 : ℝ)^5 * mass N (fun _ ↦ 1) (cell N i) =
    ∫ t in Ioc (0 : ℝ) (H N), rescaled N i t ^ 4 := by
  have hq : (0 : ℝ) < i.1 := by exact_mod_cast ((mem_windows hN).mp hi).1
  rw [mass_scaled, integral_cell hN hi, intervalIntegral.integral_of_le (H_pos hN).le]
  simp only [one_mul,rescaled,mul_pow,integral_const_mul]
  field_simp

theorem Localization.rescaled_error (b : Localization) {N : ℕ} (hN : 1 ≤ N)
    {i : Index} (hi : i ∈ windows N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (H N)) :
    |rescaled N i t - (i.1 : ℝ) * wave i t| ≤ 23 * b.C / H N ^ (b.d+1) := by
  have hp := H_pos hN
  have hc := b.pos
  rw [rescaled, ← mul_sub, abs_mul, Nat.abs_cast]
  refine (mul_le_mul ((mem_windows hN).mp hi).2.1 (b.major_point hN hi ht)
    (abs_nonneg _) hp.le).trans_eq ?_
  rw [show b.d+2 = b.d+1+1 by omega, pow_succ (H N) (b.d+1)]
  field_simp

private theorem Localization.rescaled_bound (b : Localization) {N : ℕ} (hN : 1 ≤ N)
    {i : Index} (hi : i ∈ windows N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (H N)) :
    max |rescaled N i t| |(i.1 : ℝ) * wave i t| ≤ 27 * b.C := by
  have hq : (0 : ℝ) < i.1 := by exact_mod_cast ((mem_windows hN).mp hi).1
  have hf : |(i.1 : ℝ) * wave i t| ≤ 4 * b.C := by
    unfold wave
    split <;> simpa only [mul_neg, abs_neg, mul_div_cancel₀ _ hq.ne'] using b.profile_bound ht.1
  have hc := b.pos
  refine max_le ?_ (by linarith)
  have he := (b.rescaled_error hN hi ht).trans (div_le_self (by positivity)
    (one_le_pow₀ (H_ge hN)))
  have hd := (abs_sub_abs_le_abs_sub _ _).trans he
  linarith

theorem Localization.rescaled_fourth (b : Localization) {N : ℕ} (hN : 1 ≤ N)
    {i : Index} (hi : i ∈ windows N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (H N)) :
    |rescaled N i t ^ 4 - F t ^ 4| ≤ (23 * b.C / H N ^ (b.d+1)) * 4 * (27*b.C)^3 := by
  have hq : (0 : ℝ) < i.1 := by exact_mod_cast ((mem_windows hN).mp hi).1
  have he : ((i.1 : ℝ) * wave i t)^4 = F t ^ 4 := by
    rw [mul_pow,wave_fourth]
    field_simp
  rw [← he]
  refine (abs_pow_sub_pow_le _ _ _).trans ?_
  have h := b.rescaled_bound hN hi ht
  rw [abs_mul, Nat.abs_cast] at h
  have hc := b.pos
  have hp := H_pos hN
  norm_num
  gcongr
  exact b.rescaled_error hN hi ht

private theorem Localization.rescaled_integrable (b : Localization) {N : ℕ} (hN : 1 ≤ N)
    {i : Index} (hi : i ∈ windows N) :
    IntegrableOn (fun t ↦ rescaled N i t ^ 4) (Ioc (0 : ℝ) (H N)) := by
  have hc : Continuous (point N i) := by
    change Continuous (fun t ↦ point N i t)
    by_cases h : i.2.2 = true <;> simp [point,h] <;> fun_prop
  have hm : Measurable (U N) := (SecondMoment.measurable_fareyDiscrepancy N).div_const _
  have hr : Measurable (rescaled N i) := measurable_const.mul (hm.comp hc.measurable)
  have hs : IntegrableOn (fun _ ↦ (27*b.C)^4) (Ioc (0 : ℝ) (H N)) :=
    integrableOn_const (by simp)
  refine hs.mono' (hr.pow_const 4).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((le_max_left _ _).trans (b.rescaled_bound hN hi (Ioc_subset_Icc_self ht))) 4

theorem Localization.relative_error (b : Localization) {N : ℕ} (hN : 1 ≤ N)
    {i : Index} (hi : i ∈ windows N) :
    |(i.1 : ℝ)^5 * mass N (fun _ ↦ 1) (cell N i) - (∫ t in (0 : ℝ)..H N, F t ^ 4)| ≤
      (92 * b.C * (27*b.C)^3) * (1 / H N ^ b.d) := by
  have hp := H_pos hN
  have hc := b.pos
  rw [rescaled_cell hN hi, intervalIntegral.integral_of_le hp.le,
    ← integral_sub (b.rescaled_integrable hN hi) (b.integrable.mono_set Ioc_subset_Ioi_self)]
  have he := norm_setIntegral_le_of_norm_le_const
    (s := Ioc (0 : ℝ) (H N)) (μ := volume) (f := fun t ↦ rescaled N i t ^ 4 - F t ^ 4)
    (C := (23 * b.C / H N ^ (b.d+1)) * 4 * (27*b.C)^3) (by simp)
    (fun t ht ↦ by
      simpa only [Real.norm_eq_abs] using b.rescaled_fourth hN hi (Ioc_subset_Icc_self ht))
  rw [Real.norm_eq_abs,Real.volume_real_Ioc,sub_zero,max_eq_left hp.le] at he
  refine he.trans_eq ?_
  rw [pow_succ]
  field_simp
  ring

theorem Localization.moving_half (b : Localization) {i : ℕ → Index}
    (hi : ∀ᶠ N in atTop, i N ∈ windows N) :
    Tendsto (fun N ↦ ((i N).1 : ℝ)^5 * mass N (fun _ ↦ 1) (cell N (i N)))
      atTop (𝓝 I) := by
  have ht := (H_inverse_power b.d b.hd).const_mul (92 * b.C * (27*b.C)^3)
  rw [mul_zero] at ht
  refine (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
  have hu := ht.add (b.profile_integral_limit.sub_const I).abs
  simp only [sub_self, abs_zero,add_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hu
  filter_upwards [eventually_ge_atTop 1,hi] with N hn hi'
  rw [Real.norm_eq_abs]
  exact (abs_sub_le _ (∫ t in (0 : ℝ)..H N, F t ^ 4) _).trans
    (add_le_add_left (b.relative_error hn hi') _)

theorem moving_half_of_bounded {K : ℝ} (hK : ∀ᶠ N in atTop, totalMass N ≤ K)
    {i : ℕ → Index} (hi : ∀ᶠ N in atTop, i N ∈ windows N) :
    Tendsto (fun N ↦ ((i N).1 : ℝ)^5 * mass N (fun _ ↦ 1) (cell N (i N)))
      atTop (𝓝 I) := by
  obtain ⟨b⟩ := localization_of_bounded hK
  exact b.moving_half hi

theorem moving_half_of_rh (rh : RiemannHypothesis)
    {i : ℕ → Index} (hi : ∀ᶠ N in atTop, i N ∈ windows N) :
    Tendsto (fun N ↦ ((i N).1 : ℝ)^5 * mass N (fun _ ↦ 1) (cell N (i N)))
      atTop (𝓝 I) := by
  obtain ⟨b⟩ := control_of_rh rh
  exact b.localization.moving_half hi

end FareyFourthMoment
