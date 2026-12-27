-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Test
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# Denominator weights on the interval and circle

Both sums start at zero in Lean. The reduced residue set for zero is empty.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter Topology

def atom (g : ℝ → ℝ) (q : ℕ) : ℝ :=
  (∑ a ∈ residues q, g ((a : ℝ) / q)) / (q : ℝ) ^ 5

def pair (g : ℝ → ℝ) (q : ℕ) : ℝ :=
  (∑ a ∈ residues q, (g ((a : ℝ) / q) + g (1 - (a : ℝ) / q))) / (q : ℝ) ^ 5

def weight (q : ℕ) : ℝ := (q.totient : ℝ) / (q : ℝ)^5

theorem mem_residues {q a : ℕ} : a ∈ residues q ↔ a < q ∧ a.Coprime q := by
  simp [residues]

theorem residue_unit {q a : ℕ} (ha : a ∈ residues q) :
    (a : ℝ)/q ∈ Set.Icc (0 : ℝ) 1 := by
  have he := (mem_residues.mp ha).1.le
  exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast he) (Nat.cast_nonneg _)⟩

theorem pair_zero (g : ℝ → ℝ) : pair g 0 = 0 := by simp [pair]

theorem pair_one (g : ℝ → ℝ) : pair g 1 = g 0 + g 1 := by
  simp [pair, residues, Finset.range_one]

theorem atom_one (g : ℝ → ℝ) : atom g 1 = g 0 := by
  simp [atom, residues, Finset.range_one]

theorem pair_sides (g : ℝ → ℝ) (q : ℕ) :
    (∑ j ∈ sides q, g (center ⟨q,j⟩) / (q : ℝ)^5) = pair g q := by
  rw [sides, Finset.sum_product, pair, Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have h := (mem_residues.mp ha).1
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_le a).trans_lt h
  have he : ((q-a : ℕ) : ℝ) / q = 1 - (a : ℝ) / q := by
    rw [Nat.cast_sub h.le, sub_div, div_self hq.ne']
  rw [Fintype.sum_bool]
  simp [center, num, he, add_div, add_comm]

private theorem flip_mem {q : ℕ} (hq : 1 < q) (a : ℕ) (ha : a ∈ residues q) :
    q-a ∈ residues q := by
  obtain ⟨hlt,hc⟩ := mem_residues.mp ha
  have hp : a ≠ 0 := by
    rintro rfl
    simp at hc
    omega
  exact mem_residues.mpr ⟨by omega,(Nat.coprime_self_sub_left hlt.le).mpr hc⟩

theorem pair_interior (g : ℝ → ℝ) {q : ℕ} (hq : 1 < q) : pair g q = 2 * atom g q := by
  have hp : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_lt_of_lt hq)
  have he : (∑ a ∈ residues q, g (1 - (a : ℝ)/q)) = ∑ a ∈ residues q, g ((a : ℝ)/q) := by
    refine Finset.sum_bij' (fun a _ ↦ q-a) (fun a _ ↦ q-a) (flip_mem hq) (flip_mem hq)
      (fun a ha ↦ Nat.sub_sub_self (mem_residues.mp ha).1.le)
      (fun a ha ↦ Nat.sub_sub_self (mem_residues.mp ha).1.le) ?_
    intro a ha
    rw [Nat.cast_sub (mem_residues.mp ha).1.le, sub_div, div_self hp.ne']
  rw [pair, Finset.sum_add_distrib, he, atom]
  ring

theorem pair_circle {g : ℝ → ℝ} (h : g 0 = g 1) (q : ℕ) : pair g q = 2 * atom g q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [pair_zero, atom]
  rcases (show 1 ≤ q from hq).eq_or_lt with he | hl
  · subst q
    rw [pair_one, atom_one, h, two_mul]
  · exact pair_interior g hl

theorem atom_const (q : ℕ) : atom (fun _ ↦ 1) q = weight q := by
  simp [atom, weight, residues_card]

theorem pair_const (q : ℕ) : pair (fun _ ↦ 1) q = 2 * weight q := by
  rw [pair_circle rfl, atom_const]

theorem weight_nonneg (q : ℕ) : 0 ≤ weight q := by unfold weight; positivity

theorem weight_pos {q : ℕ} (hq : 0 < q) : 0 < weight q := by
  have hp := Nat.totient_pos.mpr hq
  unfold weight
  positivity

theorem weight_bound (q : ℕ) : weight q ≤ 1 / (q : ℝ)^4 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [weight]
  calc
    _ ≤ (q : ℝ) / (q : ℝ)^5 :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.totient_le q) (by positivity)
    _ = _ := by field_simp

theorem weight_summable : Summable weight := by
  refine Summable.of_norm_bounded
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 4)) fun q ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg q)]
  exact weight_bound q

theorem atom_bound {g : ℝ → ℝ} {B : ℝ} (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ B)
    (q : ℕ) : |atom g q| ≤ B * weight q := by
  rw [atom, abs_div, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ)^5), weight, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  have he := Finset.sum_le_sum (s := residues q) fun a ha ↦ hb _ (residue_unit ha)
  simpa only [Finset.sum_const, nsmul_eq_mul, residues_card, mul_comm B] using he

theorem pair_bound {g : ℝ → ℝ} {B : ℝ} (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ B)
    (q : ℕ) : |pair g q| ≤ 2 * B * weight q := by
  have he : pair g q = atom g q + atom (fun x ↦ g (1-x)) q := by
    rw [pair, Finset.sum_add_distrib, add_div, atom, atom]
  have hr : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g (1-x)| ≤ B :=
    fun x hx ↦ hb _ ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  rw [he, two_mul, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (atom_bound hb q)
    (atom_bound (g := fun x ↦ g (1-x)) hr q))

theorem atom_summable {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1)) : Summable (atom g) := by
  obtain ⟨B,_,hb⟩ := test_bound hg
  exact Summable.of_norm_bounded (weight_summable.mul_left B)
    (fun q ↦ by simpa only [Real.norm_eq_abs] using atom_bound hb q)

theorem pair_summable {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1)) : Summable (pair g) := by
  obtain ⟨B,_,hb⟩ := test_bound hg
  exact Summable.of_norm_bounded (weight_summable.mul_left (2 * B))
    (fun q ↦ by simpa only [Real.norm_eq_abs] using pair_bound hb q)

theorem windows_pair (N : ℕ) (g : ℝ → ℝ) :
    (∑ i ∈ windows N, g (center i) / (i.1 : ℝ) ^ 5) =
      ∑ q ∈ Finset.range (⌊H N⌋₊+1), pair g q := by
  rw [windows, windowsAt, Finset.sum_sigma]
  simp only [pair_sides]
  apply Finset.sum_subset
  · intro q hq
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hq).2)
  · intro q hq hn
    simp only [Finset.mem_Icc, Finset.mem_range] at hq hn
    rw [show q = 0 by omega, pair_zero]

theorem windows_limit {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1)) :
    Tendsto (fun N ↦ ∑ i ∈ windows N, g (center i) / (i.1 : ℝ)^5)
      atTop (𝓝 (∑' q, pair g q)) := by
  simp only [windows_pair]
  refine (pair_summable hg).hasSum.tendsto_sum_nat.comp ?_
  refine tendsto_atTop.mpr fun k ↦ ?_
  filter_upwards [H_tendsto.eventually (eventually_ge_atTop (k : ℝ))] with N hn
  exact (Nat.le_floor hn).trans (Nat.le_succ _)

end FareyFourthMoment
