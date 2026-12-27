-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Integration
public import FareyFourthMoment.Localization
import Mathlib.Tactic

/-!
# The piecewise model and its joint fourth-norm error
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open MeasureTheory Set Filter Topology

def pack (N : ℕ) (f : Index → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ windows N, (cell N i).indicator (f i) x

def model (N : ℕ) : ℝ → ℝ := pack N fun i x ↦ wave i (coord N i x)
def anchor (N : ℕ) (g : ℝ → ℝ) : ℝ → ℝ := pack N fun i _ ↦ g (center i)

theorem pack_cell {N : ℕ} (hN : 1 ≤ N) (hw : 2 ≤ H N) {i : Index} (hi : i ∈ windows N)
    {x : ℝ} (hx : x ∈ cell N i) (f : Index → ℝ → ℝ) :
    pack N f x = f i x := by
  rw [pack, Finset.sum_eq_single_of_mem i hi, Set.indicator_of_mem hx]
  intro j hj hne
  exact Set.indicator_of_notMem (Set.disjoint_left.mp (cells_disjoint hN hw hi hj hne.symm) hx) _

theorem pack_off {N : ℕ} {x : ℝ} (hx : x ∉ arcs N) (f : Index → ℝ → ℝ) : pack N f x = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  exact Set.indicator_of_notMem (fun he ↦ hx (mem_iUnion₂.mpr ⟨i,hi,he⟩)) _

theorem measurable_pack (N : ℕ) {f : Index → ℝ → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable (pack N f) :=
  Finset.measurable_fun_sum _ fun i _ ↦ (hf i).indicator (measurable_cell N i)

theorem measurable_model (N : ℕ) : Measurable (model N) := by
  apply measurable_pack
  intro i
  have hc : Continuous (coord N i) := by
    unfold coord
    by_cases h : i.2.2 = true <;> simp [h] <;> fun_prop
  have he := ((continuous_F.comp hc).div_const (i.1 : ℝ)).measurable
  unfold wave
  by_cases h : i.2.2 = true
  · simp only [h, ite_true]
    exact he.neg
  · simp only [h, Bool.false_eq_true, ite_false]
    exact he

theorem measurable_anchor (N : ℕ) (g : ℝ → ℝ) : Measurable (anchor N g) :=
  measurable_pack _ fun _ ↦ measurable_const

theorem Localization.arc_error (b : Localization) {N : ℕ} (hN : 1 ≤ N) (hw : 2 ≤ H N)
    {x : ℝ} (hx : x ∈ arcs N) : |U N x - model N x| ≤ 23 * b.C / H N ^ (b.d+2) := by
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
  rw [model, pack_cell hN hw hi hx]
  have he := b.major_point hN hi (Ioo_subset_Icc_self ((cell_iff hN hi).mp hx))
  rwa [point_coord hN hi] at he

theorem Localization.model_bound (b : Localization) {N : ℕ} (hN : 1 ≤ N) (hw : 2 ≤ H N) (x : ℝ) :
    |model N x| ≤ 4 * b.C := by
  by_cases hx : x ∈ arcs N
  · obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    rw [model, pack_cell hN hw hi hx]
    exact b.wave_bound ((mem_windows hN).mp hi).1 (((cell_iff hN hi).mp hx).1.le)
  · rw [model, pack_off hx, abs_zero]
    exact mul_nonneg (by norm_num) b.pos.le

theorem Localization.model_integrable (b : Localization) {N : ℕ} (hN : 1 ≤ N) (hw : 2 ≤ H N) :
    IntegrableOn (fun x ↦ model N x ^ 4) (arcs N) := by
  have ht : IntegrableOn (fun _ ↦ (4 * b.C) ^ 4) (arcs N) :=
    integrableOn_const (volume_arcs_lt_top hN).ne
  refine ht.mono' ((measurable_model N).pow_const 4).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (b.model_bound hN hw x) 4

theorem Localization.error_integrable (b : Localization) {N : ℕ} (hN : 1 ≤ N) (hw : 2 ≤ H N) :
    IntegrableOn (fun x ↦ (U N x - model N x) ^ 4) (arcs N) := by
  have ht : IntegrableOn (fun _ ↦ (23 * b.C / H N ^ (b.d+2))^4) (arcs N) :=
    integrableOn_const (volume_arcs_lt_top hN).ne
  have hm : Measurable (U N) := (SecondMoment.measurable_fareyDiscrepancy N).div_const _
  refine ht.mono' ((hm.sub (measurable_model N)).pow_const 4).aestronglyMeasurable
    (ae_restrict_of_forall_mem (measurable_arcs N) fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (b.arc_error hN hw hx) 4

theorem Localization.joint_error (b : Localization) {N : ℕ} (hN : 1 ≤ N) (hw : 2 ≤ H N) :
    (N : ℝ) * (∫ x in arcs N, (U N x - model N x) ^ 4) ≤
      2 * (23 * b.C)^4 / H N ^ (b.d*4+6) := by
  have hp := H_pos hN
  refine (le_abs_self _).trans ((arc_integral_bound hN hw
    (K := (23 * b.C / H N ^ (b.d+2))^4) (by positivity) ?_).trans_eq ?_)
  · intro x hx
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (b.arc_error hN hw hx) 4
  · rw [pow_add, pow_add, pow_mul]
    field_simp

/-- Fourth power of the joint L⁴ error in the measure N dx. -/
theorem Localization.joint_error_limit (b : Localization) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * ∫ x in arcs N, (U N x - model N x)^4) atTop (𝓝 0) := by
  have he := (H_inverse_power (b.d*4+6) (by omega)).const_mul (2 * (23 * b.C)^4)
  simp only [mul_zero, ← mul_div_assoc, mul_one] at he
  refine squeeze_zero' (Eventually.of_forall fun N ↦ mul_nonneg (Nat.cast_nonneg _)
    (integral_nonneg fun _ ↦ fourth_nonneg _)) ?_ he
  filter_upwards [eventually_ge_atTop 1, H_tendsto.eventually (eventually_ge_atTop 2)]
    with N hn hw
  exact b.joint_error hn hw

theorem Control.joint_error (b : Control) {N : ℕ} (hN : 1 ≤ N) (hw : 2 ≤ H N) :
    (N : ℝ) * (∫ x in arcs N, (U N x - model N x) ^ 4) ≤ 2 * (23 * b.C)^4 / H N ^ 14 :=
  b.localization.joint_error hN hw

theorem joint_error_of_rh (rh : RiemannHypothesis) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * ∫ x in arcs N, (U N x - model N x)^4) atTop (𝓝 0) := by
  obtain ⟨b⟩ := control_of_rh rh
  exact b.localization.joint_error_limit

theorem joint_error_of_cancellation (h : Cancellation) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * ∫ x in arcs N, (U N x - model N x)^4) atTop (𝓝 0) := by
  obtain ⟨b⟩ := h
  obtain ⟨p,_⟩ := b.localization
  exact p.joint_error_limit

end FareyFourthMoment
