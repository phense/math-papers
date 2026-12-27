-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Model
import Mathlib.Tactic

/-!
# Testing the fourth powers on the union of cells
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open MeasureTheory Set Filter Topology

def tested (N : ℕ) (g : ℝ → ℝ) : ℝ := (N : ℝ) * ∫ x in arcs N, g x * model N x ^ 4

def frozen (N : ℕ) (g : ℝ → ℝ) : ℝ := tested N (anchor N g)

theorem Localization.tested_integrable (b : Localization) {N : ℕ} (hN : 1 ≤ N) (hw : 2 ≤ H N)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    IntegrableOn (fun x ↦ g x * model N x ^ 4) (arcs N) := by
  obtain ⟨B,_,hb⟩ := test_bound hg
  exact (b.model_integrable hN hw).bdd_mul
    ((hg.mono (arcs_unit hN)).aestronglyMeasurable (measurable_arcs N))
    (ae_restrict_of_forall_mem (measurable_arcs N) fun x hx ↦ by
      simpa only [Real.norm_eq_abs] using hb x (arcs_unit hN hx))

theorem Localization.frozen_integrable (b : Localization) {N : ℕ} (hN : 1 ≤ N) (hw : 2 ≤ H N)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    IntegrableOn (fun x ↦ anchor N g x * model N x ^ 4) (arcs N) := by
  obtain ⟨B,_,hb⟩ := test_bound hg
  refine (b.model_integrable hN hw).bdd_mul (c := B)
    (measurable_anchor N g).aestronglyMeasurable
    (ae_restrict_of_forall_mem (measurable_arcs N) ?_)
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
  rw [Real.norm_eq_abs, anchor, pack_cell hN hw hi hx]
  exact hb _ (center_unit hN hi)

theorem Localization.frozen_eq (b : Localization) {N : ℕ} (hN : 1 ≤ N) (hw : 2 ≤ H N)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    frozen N g = (∫ t in (0 : ℝ)..H N, F t ^ 4) *
      ∑ i ∈ windows N, g (center i) / (i.1 : ℝ) ^ 5 := by
  rw [frozen, tested, window_sum hN hw (b.frozen_integrable hN hw hg), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have he : EqOn (fun x ↦ anchor N g x * model N x ^ 4)
      (fun x ↦ g (center i) * wave i (coord N i x) ^ 4) (cell N i) := by
    intro x hx
    dsimp only [anchor, model]
    rw [pack_cell hN hw hi hx, pack_cell hN hw hi hx]
  rw [setIntegral_congr_fun (measurable_cell N i) he, integral_cell hN hi]
  simp only [coord_point hN hi, wave_fourth, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div]
  ring

theorem frozen_one (g : ℝ → ℝ) (hg : ∀ x, g x = 1) {N : ℕ} (hN : 1 ≤ N) (hw : 2 ≤ H N) :
    frozen N g = (N : ℝ) * ∫ x in arcs N, model N x ^ 4 := by
  unfold frozen tested
  congr 1
  apply setIntegral_congr_fun (measurable_arcs N)
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
  dsimp only [anchor]
  rw [pack_cell hN hw hi hx, hg, one_mul]

theorem Localization.power_bound (b : Localization) {N : ℕ} (hN : 1 ≤ N) (hw : 2 ≤ H N)
    {x : ℝ} (hx : x ∈ arcs N) :
    |U N x ^ 4 - model N x ^ 4| ≤ (23 * b.C / H N ^ (b.d+2)) * 4 * (4 * b.C) ^ 3 := by
  refine (abs_pow_sub_pow_le _ _ _).trans ?_
  have he := max_le (b.uniform hN (arcs_unit hN hx)) (b.model_bound hN hw x)
  have hc := b.pos
  have hp := H_pos hN
  norm_num
  gcongr
  exact b.arc_error hN hw hx

theorem Localization.test_error (b : Localization) {N : ℕ} (hN : 1 ≤ N) (hw : 2 ≤ H N)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {B : ℝ} (hb : 0 ≤ B)
    (hB : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ B) :
    |mass N g (arcs N) - tested N g| ≤ (184 * B * b.C * (4 * b.C)^3) * (1 / H N ^ b.d) := by
  have hp := H_pos hN
  have hc := b.pos
  rw [mass_scaled, tested, ← mul_sub, ← integral_sub
    ((weighted_integrable N hg).mono_set (arcs_unit hN)) (b.tested_integrable hN hw hg)]
  refine (arc_integral_bound hN hw
    (K := B * ((23 * b.C / H N ^ (b.d+2)) * 4 * (4 * b.C) ^ 3)) (by positivity) ?_).trans_eq ?_
  · intro x hx
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (hB x (arcs_unit hN hx)) (b.power_bound hN hw hx) (abs_nonneg _) hb
  · rw [pow_add]
    field_simp
    ring

theorem Localization.test_error_limit (b : Localization) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun N ↦ mass N g (arcs N) - tested N g) atTop (𝓝 0) := by
  obtain ⟨B,hb,hB⟩ := test_bound hg
  have he := (H_inverse_power b.d b.hd).const_mul (184 * B * b.C * (4 * b.C)^3)
  rw [mul_zero] at he
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ he
  filter_upwards [eventually_ge_atTop 1,H_tendsto.eventually (eventually_ge_atTop 2)]
    with N hn hw
  exact b.test_error hn hw hg hb.le hB

end FareyFourthMoment
