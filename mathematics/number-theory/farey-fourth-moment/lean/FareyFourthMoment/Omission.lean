-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Selection
import Mathlib.Tactic

/-!
# The mass of a fixed family of shrinking arcs and of its complement
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter Topology MeasureTheory Set

theorem fixed_selection_of_cancellation (hcanc : Cancellation) {s : Finset Index}
    (hs : ∀ᶠ N in atTop, s ⊆ windows N) :
    Tendsto (fun N ↦ mass N (fun _ ↦ 1) (region N s)) atTop (𝓝 (I * selectedWeight s)) := by
  have he := (selection_limit_of_cancellation hcanc (s := fun _ ↦ s) hs).add_const (I * selectedWeight s)
  simpa only [zero_add, sub_add_cancel] using he

theorem fixed_selection_of_rh (rh : RiemannHypothesis) {s : Finset Index}
    (hs : ∀ᶠ N in atTop, s ⊆ windows N) :
    Tendsto (fun N ↦ mass N (fun _ ↦ 1) (region N s)) atTop (𝓝 (I * selectedWeight s)) :=
  fixed_selection_of_cancellation (cancellation_of_rh rh) hs

theorem half_limit_of_cancellation (hcanc : Cancellation) (q a : ℕ) (u : Bool)
    (ha : a < q) (hc : a.Coprime q) :
    Tendsto (fun N ↦ mass N (fun _ ↦ 1) (cell N ⟨q,a,u⟩)) atTop (𝓝 (I / (q : ℝ)^5)) := by
  have hs : ∀ᶠ N in atTop, ({⟨q,a,u⟩} : Finset Index) ⊆ windows N := by
    filter_upwards [eventually_ge_atTop 1,H_tendsto.eventually (eventually_ge_atTop (q : ℝ))]
      with N hN hq
    exact Finset.singleton_subset_iff.mpr ((mem_windows hN).mpr
      ⟨(Nat.zero_le _).trans_lt ha,hq,ha,hc⟩)
  simpa [region, selectedWeight, div_eq_mul_inv] using fixed_selection_of_cancellation hcanc hs

theorem half_limit_of_rh (rh : RiemannHypothesis) (q a : ℕ) (u : Bool)
    (ha : a < q) (hc : a.Coprime q) :
    Tendsto (fun N ↦ mass N (fun _ ↦ 1) (cell N ⟨q,a,u⟩)) atTop (𝓝 (I / (q : ℝ)^5)) :=
  half_limit_of_cancellation (cancellation_of_rh rh) q a u ha hc

/-- All reduced residues, with both orientations, for the supplied denominators. -/
def family (d : Finset ℕ) : Finset Index := d.sigma sides

theorem family_weight (d : Finset ℕ) : selectedWeight (family d) = 2 * ∑ q ∈ d, weight q := by
  rw [selectedWeight, family, Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact (pair_sides (fun _ ↦ 1) q).trans (pair_const q)

theorem family_eventually (d : Finset ℕ) : ∀ᶠ N in atTop, family d ⊆ windows N := by
  filter_upwards [eventually_ge_atTop 1,H_tendsto.eventually (eventually_ge_atTop ((d.sup id : ℕ) : ℝ))]
    with N hn hd
  intro i hi
  obtain ⟨hq,hside⟩ := Finset.mem_sigma.mp hi
  have hu : i.1 ≤ d.sup id := Finset.le_sup (f := id) hq
  obtain ⟨ha,hc⟩ := mem_residues.mp (Finset.mem_product.mp hside).1
  exact (mem_windows hn).mpr ⟨(Nat.zero_le _).trans_lt ha,
    (by exact_mod_cast hu : (i.1 : ℝ) ≤ ((d.sup id : ℕ) : ℝ)).trans hd,ha,hc⟩

theorem family_limit_of_cancellation (hcanc : Cancellation) (d : Finset ℕ) :
    Tendsto (fun N ↦ mass N (fun _ ↦ 1) (region N (family d)))
      atTop (𝓝 (2 * I * ∑ q ∈ d, weight q)) := by
  have he := fixed_selection_of_cancellation hcanc (family_eventually d)
  rw [family_weight, ← mul_assoc, mul_comm I 2] at he
  exact he

theorem family_limit_of_rh (rh : RiemannHypothesis) (d : Finset ℕ) :
    Tendsto (fun N ↦ mass N (fun _ ↦ 1) (region N (family d)))
      atTop (𝓝 (2 * I * ∑ q ∈ d, weight q)) :=
  family_limit_of_cancellation (cancellation_of_rh rh) d

theorem missed_limit_of_cancellation (hcanc : Cancellation) (d : Finset ℕ) :
    Tendsto (fun N ↦ mass N (fun _ ↦ 1) (Icc 0 1 \ region N (family d)))
      atTop (𝓝 (C₄ - 2 * I * ∑ q ∈ d, weight q)) := by
  have ht : Tendsto (fun N ↦ mass N (fun _ ↦ 1) (Icc 0 1)) atTop (𝓝 C₄) := by
    simpa only [mass,one_mul] using total_limit_of_cancellation hcanc
  refine (ht.sub (family_limit_of_cancellation hcanc d)).congr' ?_
  filter_upwards [eventually_ge_atTop 1,family_eventually d] with N hn hd
  have he := integral_inter_add_sdiff (measurable_region N (family d))
    (test_integrable N (g := fun _ ↦ 1) continuousOn_const)
  rw [inter_eq_right.mpr ((region_subset hd).trans (arcs_unit hn))] at he
  dsimp only [mass]
  rw [← he, add_div, add_sub_cancel_left]

theorem missed_limit_of_rh (rh : RiemannHypothesis) (d : Finset ℕ) :
    Tendsto (fun N ↦ mass N (fun _ ↦ 1) (Icc 0 1 \ region N (family d)))
      atTop (𝓝 (C₄ - 2 * I * ∑ q ∈ d, weight q)) :=
  missed_limit_of_cancellation (cancellation_of_rh rh) d

theorem missed_cutoff_of_cancellation (hcanc : Cancellation) (Q : ℕ) :
    Tendsto (fun N ↦ mass N (fun _ ↦ 1) (Icc 0 1 \ region N (family (Finset.range (Q+1)))))
      atTop (𝓝 (2 * I * tail Q)) := by
  have he := missed_limit_of_cancellation hcanc (Finset.range (Q+1))
  rwa [total_eq, (omitted_mass_of_cancellation hcanc Q).1] at he

theorem missed_cutoff_of_rh (rh : RiemannHypothesis) (Q : ℕ) :
    Tendsto (fun N ↦ mass N (fun _ ↦ 1) (Icc 0 1 \ region N (family (Finset.range (Q+1)))))
      atTop (𝓝 (2 * I * tail Q)) :=
  missed_cutoff_of_cancellation (cancellation_of_rh rh) Q

end FareyFourthMoment
