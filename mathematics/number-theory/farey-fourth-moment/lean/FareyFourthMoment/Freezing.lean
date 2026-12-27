-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Weights
import Mathlib.Tactic

/-!
# Replacing a continuous test by its values at the centers

Uniform continuity may have no power rate. The cost is its modulus at H/N
times a bounded integral of the model, with no factor for the number of cells.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter Topology MeasureTheory Set

theorem Localization.frozen_limit (b : Localization) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun N ↦ frozen N g) atTop (𝓝 (I * ∑' q, pair g q)) := by
  refine (b.profile_integral_limit.mul (windows_limit hg)).congr' ?_
  filter_upwards [eventually_ge_atTop 1,H_tendsto.eventually (eventually_ge_atTop 2)]
    with N hn hw
  exact (b.frozen_eq hn hw hg).symm

theorem Localization.model_mass_limit (b : Localization) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * ∫ x in arcs N, model N x ^ 4)
      atTop (𝓝 (I * ∑' q, pair (fun _ ↦ 1) q)) := by
  refine (b.frozen_limit (g := fun _ ↦ 1) continuousOn_const).congr' ?_
  filter_upwards [eventually_ge_atTop 1,H_tendsto.eventually (eventually_ge_atTop 2)]
    with N hn hw
  exact frozen_one _ (fun _ ↦ rfl) hn hw

theorem anchor_near {N : ℕ} (hN : 1 ≤ N) (hw : 2 ≤ H N) (g : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ arcs N) :
    ∃ c ∈ Icc (0 : ℝ) 1, anchor N g x = g c ∧ dist x c ≤ H N / N := by
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
  refine ⟨center i, center_unit hN hi, pack_cell hN hw hi hx _, ?_⟩
  have he := point_dist hN hi (Ioo_subset_Icc_self ((cell_iff hN hi).mp hx))
  rwa [point_coord hN hi] at he

theorem Localization.anchor_error (b : Localization) {N : ℕ} (hN : 1 ≤ N) (hw : 2 ≤ H N)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {ε : ℝ}
    (hε : ∀ x ∈ arcs N, |g x - anchor N g x| ≤ ε) :
    |tested N g - frozen N g| ≤ ε * ((N : ℝ) * ∫ x in arcs N, model N x ^ 4) := by
  have ht := b.tested_integrable hN hw hg
  have hf := b.frozen_integrable hN hw hg
  rw [frozen, tested, tested, ← mul_sub, ← integral_sub ht hf, abs_mul, Nat.abs_cast,
    mul_left_comm ε, ← integral_const_mul]
  refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ?_) (Nat.cast_nonneg _)
  refine setIntegral_mono_on (ht.sub hf).abs ((b.model_integrable hN hw).const_mul ε)
    (measurable_arcs N) ?_
  intro x hx
  simp only [← sub_mul, abs_mul, abs_of_nonneg (fourth_nonneg (model N x))]
  exact mul_le_mul_of_nonneg_right (hε x hx) (fourth_nonneg _)

theorem Localization.anchor_error_limit (b : Localization) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun N ↦ tested N g - frozen N g) atTop (𝓝 0) := by
  let L := I * ∑' q, pair (fun _ ↦ 1) q
  let K := |L| + 1
  have hk : 0 < K := by unfold K; positivity
  have hl : L < K := (le_abs_self L).trans_lt (lt_add_one _)
  have he := b.model_mass_limit.eventually (gt_mem_nhds hl)
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hg
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hη := div_pos hε hk
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu _ hη
  filter_upwards [eventually_ge_atTop 1,H_tendsto.eventually (eventually_ge_atTop 2),
    H_width.eventually (gt_mem_nhds hδ), he] with N hn hw hwidth hmass
  rw [Real.dist_eq, sub_zero]
  have hdist : ∀ x ∈ arcs N, |g x - anchor N g x| ≤ ε / K := by
    intro x hx
    obtain ⟨c,hc,hval,hxc⟩ := anchor_near hn hw g hx
    rw [hval, ← Real.dist_eq]
    exact (hd x (arcs_unit hn hx) c hc (hxc.trans_lt hwidth)).le
  refine (b.anchor_error hn hw hg hdist).trans_lt ?_
  exact (mul_lt_mul_of_pos_left hmass hη).trans_eq (div_mul_cancel₀ _ hk.ne')

theorem Localization.arc_limit (b : Localization) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun N ↦ mass N g (arcs N)) atTop (𝓝 (I * ∑' q, pair g q)) := by
  have ht := (b.test_error_limit hg).add ((b.anchor_error_limit hg).add (b.frozen_limit hg))
  simpa only [zero_add, sub_add_cancel] using ht

end FareyFourthMoment
