-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Total
import Mathlib.Tactic

/-!
# Moving selections of peaks

A weak limit alone cannot compute the mass of shrinking sets. Here the
error is uniform over all subfamilies of the oriented half arcs.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter Topology MeasureTheory Set

def region (N : ℕ) (s : Finset Index) : Set ℝ := ⋃ i ∈ s, cell N i

def selectedWeight (s : Finset Index) : ℝ := ∑ i ∈ s, 1 / (i.1 : ℝ)^5

theorem measurable_region (N : ℕ) (s : Finset Index) : MeasurableSet (region N s) :=
  s.finite_toSet.measurableSet_biUnion (fun i _ ↦ measurable_cell N i)

theorem region_subset {N : ℕ} {s : Finset Index} (hs : s ⊆ windows N) :
    region N s ⊆ arcs N := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨i,hs hi,hx⟩

theorem selected_nonneg (s : Finset Index) : 0 ≤ selectedWeight s :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

theorem selected_bound {N : ℕ} {s : Finset Index} (hs : s ⊆ windows N) :
    selectedWeight s ≤ 2 * ∑' q, weight q := by
  have he := windows_pair N (fun _ ↦ 1)
  simp only [pair_const, ← Finset.mul_sum] at he
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ ↦
    by positivity : ∀ i ∈ windows N, i ∉ s → 0 ≤ 1 / (i.1 : ℝ)^5)).trans ?_
  rw [he]
  exact mul_le_mul_of_nonneg_left (weight_summable.sum_le_tsum _ (fun q _ ↦ weight_nonneg q))
    (by norm_num)

theorem Localization.selection_model (b : Localization) {N : ℕ} (hN : 1 ≤ N) (hw : 2 ≤ H N)
    {s : Finset Index} (hs : s ⊆ windows N) :
    (N : ℝ) * (∫ x in region N s, model N x ^ 4) =
      (∫ t in (0 : ℝ)..H N, F t ^ 4) * selectedWeight s := by
  have hd : (↑s : Set Index).PairwiseDisjoint (cell N) :=
    fun _ hi _ hj hne ↦ cells_disjoint hN hw (hs hi) (hs hj) hne
  have ht := b.model_integrable hN hw
  rw [region, integral_biUnion_finset s (fun i _ ↦ measurable_cell N i) hd
    (fun i hi ↦ ht.mono_set (Set.subset_biUnion_of_mem (hs hi))),
    Finset.mul_sum, selectedWeight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have he : EqOn (fun x ↦ model N x ^ 4) (fun x ↦ wave i (coord N i x) ^ 4) (cell N i) := by
    intro x hx
    dsimp only [model]
    rw [pack_cell hN hw (hs hi) hx]
  rw [setIntegral_congr_fun (measurable_cell N i) he, integral_cell hN (hs hi)]
  simp only [coord_point hN (hs hi), wave_fourth, intervalIntegral.integral_div]
  ring

theorem Localization.selection_error (b : Localization) {N : ℕ} (hN : 1 ≤ N) (hw : 2 ≤ H N)
    {s : Finset Index} (hs : s ⊆ windows N) :
    |mass N (fun _ ↦ 1) (region N s) - (∫ t in (0 : ℝ)..H N, F t ^ 4) * selectedWeight s| ≤
      (184 * b.C * (4 * b.C)^3) * (1 / H N ^ b.d) := by
  have hp := H_pos hN
  have hc := b.pos
  have hu : IntegrableOn (fun x ↦ U N x ^ 4) (region N s) := by
    simpa only [one_mul] using
      (weighted_integrable N (g := fun _ ↦ 1) continuousOn_const).mono_set
        ((region_subset hs).trans (arcs_unit hN))
  have hm := (b.model_integrable hN hw).mono_set (region_subset hs)
  rw [← b.selection_model hN hw hs, mass_scaled]
  simp only [one_mul]
  rw [← mul_sub, ← integral_sub hu hm, ← inter_eq_right.mpr (region_subset hs),
    ← setIntegral_indicator (measurable_region N s)]
  refine (arc_integral_bound hN hw
    (K := (23 * b.C / H N ^ (b.d+2)) * 4 * (4 * b.C) ^ 3) (by positivity) ?_).trans_eq ?_
  · intro x hx
    by_cases h : x ∈ region N s
    · rw [indicator_of_mem h]
      exact b.power_bound hN hw hx
    · rw [indicator_of_notMem h, abs_zero]
      positivity
  · rw [pow_add]
    field_simp
    ring

theorem Localization.selection_bound (b : Localization) {N : ℕ} (hN : 1 ≤ N) (hw : 2 ≤ H N)
    {s : Finset Index} (hs : s ⊆ windows N) :
    |mass N (fun _ ↦ 1) (region N s) - I * selectedWeight s| ≤
      (184 * b.C * (4 * b.C)^3) * (1 / H N ^ b.d) +
      |(∫ t in (0 : ℝ)..H N, F t ^ 4) - I| * (2 * ∑' q, weight q) := by
  refine (abs_sub_le _ ((∫ t in (0 : ℝ)..H N, F t ^ 4) * selectedWeight s) _).trans
    (add_le_add (b.selection_error hN hw hs) ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (selected_nonneg s)]
  exact mul_le_mul_of_nonneg_left (selected_bound hs) (abs_nonneg _)

/-- No stability or regularity of the selected indices is required. -/
theorem Localization.selection_limit (b : Localization) {s : ℕ → Finset Index}
    (hs : ∀ᶠ N in atTop, s N ⊆ windows N) :
    Tendsto (fun N ↦ mass N (fun _ ↦ 1) (region N (s N)) - I * selectedWeight (s N))
      atTop (𝓝 0) := by
  have ht := ((H_inverse_power b.d b.hd).const_mul (184 * b.C * (4 * b.C)^3)).add
    ((b.profile_integral_limit.sub_const I).abs.mul_const (2 * ∑' q, weight q))
  simp only [mul_zero, sub_self, abs_zero, zero_mul, zero_add] at ht
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop 1,H_tendsto.eventually (eventually_ge_atTop 2), hs]
    with N hn hw hs'
  exact b.selection_bound hn hw hs'

theorem selection_limit_of_rh (rh : RiemannHypothesis) {s : ℕ → Finset Index}
    (hs : ∀ᶠ N in atTop, s N ⊆ windows N) :
    Tendsto (fun N ↦ mass N (fun _ ↦ 1) (region N (s N)) - I * selectedWeight (s N))
      atTop (𝓝 0) := by
  obtain ⟨b⟩ := control_of_rh rh
  exact b.localization.selection_limit hs

theorem selection_limit_of_cancellation (h : Cancellation) {s : ℕ → Finset Index}
    (hs : ∀ᶠ N in atTop, s N ⊆ windows N) :
    Tendsto (fun N ↦ mass N (fun _ ↦ 1) (region N (s N)) - I * selectedWeight (s N))
      atTop (𝓝 0) := by
  obtain ⟨b⟩ := h
  obtain ⟨p,_⟩ := b.localization
  exact p.selection_limit hs

end FareyFourthMoment
