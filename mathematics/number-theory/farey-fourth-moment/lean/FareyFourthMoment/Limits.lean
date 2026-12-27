-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Freezing
import Mathlib.Tactic

/-!
# Weak limits in test-function form

Tests are real valued. On the interval the two endpoint values may differ.
On the circle the proof requires only equality of those values.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter Topology MeasureTheory Set

theorem rest_limit_of_rh (rh : RiemannHypothesis)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun N ↦ mass N g (rest N)) atTop (𝓝 0) := by
  refine minor_integral_of_rh rh hg ?_
  filter_upwards [eventually_ge_atTop 1] with N hn
  exact ⟨measurable_rest N, sdiff_subset, fun _ hx ↦ rest_away hn hx⟩

theorem split_mass {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    mass N g (arcs N) + mass N g (rest N) = mass N g (Icc 0 1) := by
  have he := integral_inter_add_sdiff (measurable_arcs N) (test_integrable N hg)
  rw [inter_eq_right.mpr (arcs_unit hN)] at he
  rw [mass, mass, mass, rest, ← add_div, he]

theorem paired_limit_of_cancellation (hcanc : Cancellation)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun N ↦ mass N g (Icc 0 1)) atTop (𝓝 (I * ∑' q, pair g q)) := by
  obtain ⟨b⟩ := hcanc
  obtain ⟨p,_⟩ := b.localization
  have he := (p.arc_limit hg).add (b.rest_test hg)
  rw [add_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hn
  exact split_mass hn hg

theorem paired_limit_of_rh (rh : RiemannHypothesis)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun N ↦ mass N g (Icc 0 1)) atTop (𝓝 (I * ∑' q, pair g q)) := by
  obtain ⟨b⟩ := control_of_rh rh
  have he := (b.localization.arc_limit hg).add (rest_limit_of_rh rh hg)
  rw [add_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hn
  exact split_mass hn hg

/-- Each endpoint receives I, every interior reduced fraction receives 2I/q^5. -/
theorem interval_limit_of_cancellation (hcanc : Cancellation)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun N ↦ mass N g (Icc 0 1)) atTop
      (𝓝 (I * (g 0 + g 1) + 2 * I * ∑' k : ℕ, atom g (k+2))) := by
  have he : (∑' q, pair g q) = g 0 + g 1 + 2 * ∑' k : ℕ, atom g (k+2) := by
    rw [← (pair_summable hg).sum_add_tsum_nat_add 2, Finset.sum_range_succ,
      Finset.sum_range_one, pair_zero, zero_add, pair_one, ← tsum_mul_left]
    exact congrArg (_ + ·) (tsum_congr fun k ↦ pair_interior g (by omega : 1 < k+2))
  have ht := paired_limit_of_cancellation hcanc hg
  rw [he, mul_add, ← mul_assoc, mul_comm I 2] at ht
  exact ht

theorem interval_limit_of_rh (rh : RiemannHypothesis)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun N ↦ mass N g (Icc 0 1)) atTop
      (𝓝 (I * (g 0 + g 1) + 2 * I * ∑' k : ℕ, atom g (k+2))) :=
  interval_limit_of_cancellation (cancellation_of_rh rh) hg

/-- Count the class of zero just once, with both half profiles. -/
theorem circle_limit_of_cancellation (hcanc : Cancellation)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) (h : g 0 = g 1) :
    Tendsto (fun N ↦ mass N g (Icc 0 1)) atTop (𝓝 (2 * I * ∑' q, atom g q)) := by
  have he : (∑' q, pair g q) = 2 * ∑' q, atom g q := by
    rw [← tsum_mul_left]
    exact tsum_congr (pair_circle h)
  have ht := paired_limit_of_cancellation hcanc hg
  rw [he, ← mul_assoc, mul_comm I 2] at ht
  exact ht

theorem circle_limit_of_rh (rh : RiemannHypothesis)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) (h : g 0 = g 1) :
    Tendsto (fun N ↦ mass N g (Icc 0 1)) atTop (𝓝 (2 * I * ∑' q, atom g q)) :=
  circle_limit_of_cancellation (cancellation_of_rh rh) hg h

theorem periodic_limit_of_cancellation (hcanc : Cancellation)
    {g : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g 1) :
    Tendsto (fun N ↦ mass N g (Icc 0 1)) atTop (𝓝 (2 * I * ∑' q, atom g q)) :=
  circle_limit_of_cancellation hcanc hg.continuousOn (by simpa only [zero_add] using (hp 0).symm)

theorem periodic_limit_of_rh (rh : RiemannHypothesis)
    {g : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g 1) :
    Tendsto (fun N ↦ mass N g (Icc 0 1)) atTop (𝓝 (2 * I * ∑' q, atom g q)) :=
  periodic_limit_of_cancellation (cancellation_of_rh rh) hg hp

theorem constant_limit_of_cancellation (hcanc : Cancellation) :
    Tendsto (fun N : ℕ ↦ (∫ x in Icc (0 : ℝ) 1, Rat.fareyDiscrepancy N x ^ 4) / (N : ℝ)^3)
      atTop (𝓝 (2 * I * ∑' q, weight q)) := by
  simpa only [mass, one_mul, atom_const] using
    (circle_limit_of_cancellation hcanc (g := fun _ ↦ 1) continuousOn_const rfl)

theorem constant_limit_of_rh (rh : RiemannHypothesis) :
    Tendsto (fun N : ℕ ↦ (∫ x in Icc (0 : ℝ) 1, Rat.fareyDiscrepancy N x ^ 4) / (N : ℝ)^3)
      atTop (𝓝 (2 * I * ∑' q, weight q)) :=
  constant_limit_of_cancellation (cancellation_of_rh rh)

end FareyFourthMoment
