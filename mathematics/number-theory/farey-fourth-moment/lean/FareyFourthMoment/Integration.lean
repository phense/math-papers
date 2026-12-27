-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Geometry
public import FareyFourthMoment.MinorIntegral
import Mathlib.Tactic

/-!
# Changes of variable and the total length of the arcs
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open MeasureTheory Set

theorem residues_card (q : ℕ) : (residues q).card = q.totient := by
  rw [residues, Nat.totient_eq_card_coprime]
  congr 1
  apply Finset.filter_congr
  exact fun a _ ↦ Nat.coprime_comm

theorem sides_card (q : ℕ) : (sides q).card = q.totient * 2 := by
  simp [sides, residues_card]

theorem Frame.integral_cell {N : ℕ} {S : ℝ} (w : Frame N S) {i : Index} (hi : i ∈ windowsAt S)
    (f : ℝ → ℝ) :
    (N : ℝ) * (∫ x in cellAt N S i, f x) = (∫ t in (0 : ℝ)..S, f (point N i t)) / i.1 := by
  have hp := w.hp
  have hN := w.hn
  have hq : (0 : ℝ) < i.1 := by exact_mod_cast (w.mem_windows.mp hi).1
  have hc : (i.1 : ℝ) * N ≠ 0 := by positivity
  have hw : 0 ≤ S / (i.1 * (N : ℝ)) := by positivity
  by_cases hs : i.2.2 = true
  · simp only [point, cellAt, hs, ite_true]
    rw [intervalIntegral.integral_comp_sub_div f hc, zero_div, sub_zero, smul_eq_mul,
      intervalIntegral.integral_of_le (sub_le_self _ hw), integral_Ioc_eq_integral_Ioo]
    field_simp
  · simp only [point, cellAt, hs, Bool.false_eq_true, ite_false]
    rw [intervalIntegral.integral_comp_add_div f hc, zero_div, add_zero, smul_eq_mul,
      intervalIntegral.integral_of_le (le_add_of_nonneg_right hw), integral_Ioc_eq_integral_Ioo]
    field_simp

theorem Frame.window_sum {N : ℕ} {S : ℝ} (w : Frame N S) (hw : 2*S^2 < N) {f : ℝ → ℝ}
    (hf : IntegrableOn f (arcsAt N S)) :
    (N : ℝ) * (∫ x in arcsAt N S, f x) =
      ∑ i ∈ windowsAt S, (N : ℝ) * ∫ x in cellAt N S i, f x := by
  rw [arcsAt, integral_biUnion_finset (windowsAt S) (fun i _ ↦ measurable_cellAt N S i)
    (w.cells_disjoint hw) (fun i hi ↦ hf.mono_set (Set.subset_biUnion_of_mem hi)), Finset.mul_sum]

theorem integral_cell {N : ℕ} (hN : 1 ≤ N) {i : Index} (hi : i ∈ windows N)
    (f : ℝ → ℝ) :
    (N : ℝ) * (∫ x in cell N i, f x) = (∫ t in (0 : ℝ)..H N, f (point N i t)) / i.1 :=
  (standardFrame hN).integral_cell hi f

theorem window_sum {N : ℕ} (hN : 1 ≤ N) (hw : 2 ≤ H N) {f : ℝ → ℝ}
    (hf : IntegrableOn f (arcs N)) :
    (N : ℝ) * (∫ x in arcs N, f x) =
      ∑ i ∈ windows N, (N : ℝ) * ∫ x in cell N i, f x :=
  (standardFrame hN).window_sum (H_gap hw) hf

theorem volume_arcs_lt_top {N : ℕ} (hN : 1 ≤ N) : volume (arcs N) < ⊤ :=
  (measure_mono (arcs_unit hN)).trans_lt (by simp)

theorem volume_arcs {N : ℕ} (hN : 1 ≤ N) (hw : 2 ≤ H N) :
    (N : ℝ) * volume.real (arcs N) =
      ∑ q ∈ Finset.Icc 1 ⌊H N⌋₊, (q.totient : ℝ) * 2 * (H N / q) := by
  have hf : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (arcs N) :=
    integrableOn_const (volume_arcs_lt_top hN).ne
  calc
    _ = (N : ℝ) * (∫ _ in arcs N, (1 : ℝ)) := by rw [setIntegral_const, smul_eq_mul, mul_one]
    _ = ∑ i ∈ windows N, H N / (i.1 : ℝ) := by
      rw [window_sum hN hw hf]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [integral_cell hN hi, intervalIntegral.integral_const]
      simp
    _ = _ := by
      rw [windows, windowsAt, Finset.sum_sigma]
      simp [Finset.sum_const, nsmul_eq_mul, sides_card]

theorem volume_arcs_le {N : ℕ} (hN : 1 ≤ N) (hw : 2 ≤ H N) :
    (N : ℝ) * volume.real (arcs N) ≤ 2 * H N ^ 2 := by
  have hp := H_pos hN
  rw [volume_arcs hN hw]
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 ⌊H N⌋₊, 2 * H N := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      have hq' : 0 < q := (Finset.mem_Icc.mp hq).1
      calc
        _ ≤ (q : ℝ) * 2 * (H N / q) := by
          gcongr
          exact Nat.totient_le _
        _ = _ := by field_simp
    _ = (⌊H N⌋₊ : ℝ) * (2 * H N) := by simp
    _ ≤ H N * (2 * H N) := by gcongr; exact Nat.floor_le hp.le
    _ = _ := by ring

/-- A uniform error on the cells pays for their total scaled length only once. -/
theorem arc_integral_bound {N : ℕ} (hN : 1 ≤ N) (hw : 2 ≤ H N) {f : ℝ → ℝ} {K : ℝ}
    (hk : 0 ≤ K) (hf : ∀ x ∈ arcs N, |f x| ≤ K) :
    |(N : ℝ) * ∫ x in arcs N, f x| ≤ K * (2 * H N ^ 2) := by
  have he := norm_setIntegral_le_of_norm_le_const (f := f) (C := K) (volume_arcs_lt_top hN)
    (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hf x hx)
  rw [Real.norm_eq_abs] at he
  rw [abs_mul, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (volume_arcs_le hN hw) hk

end FareyFourthMoment
