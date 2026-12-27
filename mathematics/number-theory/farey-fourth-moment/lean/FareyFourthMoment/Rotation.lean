-- SPDX-License-Identifier: CC-BY-4.0
module

public import Mathlib.Algebra.Order.Floor.BigOperators
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-!
# Sliding sums of centered fractional parts

Hermite's identity and the one-sided slope bound apply at integer arguments too.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Finset

def saw (z : ℝ) : ℝ := Int.fract z - 1 / 2

def rotation (m : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Icc 1 m, saw (k * x)

theorem abs_saw (x : ℝ) : |saw x| ≤ 1 / 2 := by
  unfold saw
  rw [abs_le]
  constructor <;> linarith [Int.fract_nonneg x, Int.fract_lt_one x]

theorem saw_step {u v : ℝ} (h : u ≤ v) : saw v ≤ saw u + (v - u) := by
  have hh : (⌊u⌋ : ℝ) ≤ ⌊v⌋ := by exact_mod_cast Int.floor_mono h
  unfold saw Int.fract
  linarith

theorem saw_period (x : ℝ) (n : ℕ) : saw (x + n) = saw x := by
  simp [saw, Int.fract_add_natCast]

private theorem grid_sum (z : ℝ) {q : ℕ} (hq : 0 < q) :
    ∑ j ∈ range q, saw (z + j / (q : ℝ)) = saw (q * z) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hs := congrArg (Nat.cast : ℕ → ℝ) (Finset.sum_range_id_mul_two q)
  rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hq] at hs
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at hs
  have hf := congrArg (Int.cast : ℤ → ℝ) (Int.sum_floor_add_div z q)
  rw [Int.cast_sum] at hf
  unfold saw Int.fract
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div, hf]
  have hv : (∑ j ∈ range q, (j : ℝ)) / (q : ℝ) = ((q : ℝ) - 1) / 2 := by
    rw [div_eq_iff hqr.ne']
    linarith
  rw [hv]
  ring

theorem saw_grid (z : ℝ) {a q : ℕ} (hq : 0 < q) (ha : Nat.Coprime a q) :
    ∑ j ∈ range q, saw (z + (j : ℝ) * a / q) = saw (q * z) := by
  let f (j : ℕ) := j * a % q
  have hi : Set.InjOn f (↑(range q) : Set ℕ) := by
    intro i hi j hj hij
    have hc : i * a ≡ j * a [MOD q] := hij
    exact (Nat.ModEq.cancel_right_of_coprime ha.symm hc).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have he : (range q).image f = range q := by
    apply eq_of_subset_of_card_le
    · intro i h
      obtain ⟨j, _, rfl⟩ := mem_image.mp h
      exact mem_range.mpr (Nat.mod_lt _ hq)
    · rw [card_image_of_injOn hi]
  have hg := grid_sum z hq
  conv_lhs at hg => rw [← he, sum_image hi]
  refine Eq.trans (sum_congr rfl fun j _ ↦ ?_) hg
  have hd := congrArg (Nat.cast : ℕ → ℝ) (Nat.mod_add_div (j * a) q)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at hd
  have hr : (0 : ℝ) < q := by exact_mod_cast hq
  rw [show z + (j : ℝ) * a / q = z + (f j : ℝ) / q + ((j * a / q : ℕ) : ℝ) by
        dsimp only [f]; field_simp; linarith, saw_period]

private lemma shift_sum (m j : ℕ) (x : ℝ) :
    |(∑ k ∈ Icc 1 m, saw (((k : ℝ) + j) * x)) - rotation m x| ≤ j := by
  let f (i : ℕ) := saw (((i : ℝ) + 1) * x)
  have he (r : ℕ) : ∑ k ∈ Icc 1 m, saw (((k : ℝ) + r) * x) =
      ∑ i ∈ range m, f (r + i) := by
    rw [show Icc 1 m = Ico 1 (m + 1) by ext; simp,
      sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp [f]
    push_cast
    ring_nf
  have hu : rotation m x = ∑ i ∈ range m, f i := by
    simpa [rotation] using he 0
  have hh := sum_range_add f j m
  rw [Nat.add_comm j m, sum_range_add] at hh
  rw [he, hu, show (∑ i ∈ range m, f (j + i)) - ∑ i ∈ range m, f i =
      (∑ i ∈ range j, f (m + i)) - ∑ i ∈ range j, f i by linarith, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ range j, |f (m + i) - f i| ≤ ∑ _ ∈ range j, (1 : ℝ) := by
         apply sum_le_sum
         intro i _
         refine (abs_sub _ _).trans ?_
         exact (add_le_add (abs_saw _) (abs_saw _)).trans (by norm_num)
       _ = j := by simp

private lemma window {a q : ℕ} (hq : 0 < q) (ha : Nat.Coprime a q)
    {x y : ℝ} (hxy : (q : ℝ) * x = a + y) (hy : 0 ≤ y) (k : ℕ) :
    let w := ∑ j ∈ range q, saw (((k : ℝ) + j) * x)
    saw (((k : ℝ) + q) * y) - q * y ≤ w ∧ w ≤ saw (k * y) + q * y := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hs (j : ℕ) (hj : j ∈ range q) :
      let u := k * x + (j : ℝ) * a / q
      let v := ((k : ℝ) + j) * x
      u ≤ v ∧ v ≤ u + y := by
    have e : ((k : ℝ) + j) * x = k * x + (j : ℝ) * a / q + j * y / q := by
      field_simp
      nlinarith [congrArg (fun z : ℝ ↦ (j : ℝ) * z) hxy]
    have hjq : (j : ℝ) ≤ q := by exact_mod_cast (mem_range.mp hj).le
    have h1 : (j : ℝ) * y / q ≤ y := (div_le_iff₀ hqr).mpr (by nlinarith)
    dsimp only
    rw [e]
    constructor <;> linarith [show (0 : ℝ) ≤ j * y / q by positivity]
  have hh (z : ℝ) : ∑ j ∈ range q, saw (k * x + z + (j : ℝ) * a / q) =
      saw (k * y + q * z) := by
    rw [saw_grid _ hq ha, show q * (k * x + z) = k * y + q * z + ((k * a : ℕ) : ℝ) by
      push_cast; nlinarith [congrArg (fun u : ℝ ↦ (k : ℝ) * u) hxy], saw_period]
  have h1 := hh y
  have h0 := hh 0
  simp only [add_zero, mul_zero] at h0
  have hconst : (q : ℝ) * y = ∑ _ ∈ range q, y := by simp
  dsimp only
  constructor
  · rw [add_mul, ← h1, hconst, ← sum_sub_distrib]
    apply sum_le_sum
    intro j hj
    obtain ⟨hl, hu⟩ := hs j hj
    have ht := saw_step hu
    rw [add_right_comm (k * x) y]
    linarith
  · rw [← h0, hconst, ← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    obtain ⟨hl, hu⟩ := hs j hj
    linarith [saw_step hl]

/-- Comparison with the small rotation. No restriction on the number of full periods. -/
theorem rotation_transfer (m : ℕ) {a q : ℕ} (hq : 0 < q) (ha : Nat.Coprime a q)
    {x y : ℝ} (hxy : (q : ℝ) * x = a + y) (hy : 0 ≤ y) :
    |rotation m x - rotation m y / q| ≤ 2 * q + m * y := by
  let W := ∑ k ∈ Icc 1 m, ∑ j ∈ range q, saw (((k : ℝ) + j) * x)
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0 : ℝ) < q := by linarith
  have hw : |W - q * rotation m x| ≤ (q : ℝ) * q := by
    dsimp only [W]
    rw [sum_comm, show (q : ℝ) * rotation m x = ∑ _ ∈ range q, rotation m x by simp,
      ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ range q, (q : ℝ) :=
        sum_le_sum fun j hj ↦ (shift_sum m j x).trans (by exact_mod_cast (mem_range.mp hj).le)
      _ = _ := by simp
  have hu : W ≤ rotation m y + m * (q * y) := by
    simpa only [W, rotation, sum_add_distrib, sum_const, nsmul_eq_mul,
      Nat.card_Icc, Nat.add_sub_cancel] using
      sum_le_sum (s := Icc 1 m) fun k _ ↦ (window hq ha hxy hy k).2
  have hl : (∑ k ∈ Icc 1 m, saw (((k : ℝ) + q) * y)) - m * (q * y) ≤ W := by
    simpa only [W, sum_sub_distrib, sum_const, nsmul_eq_mul,
      Nat.card_Icc, Nat.add_sub_cancel] using
      sum_le_sum (s := Icc 1 m) fun k _ ↦ (window hq ha hxy hy k).1
  obtain ⟨hl', hu'⟩ := abs_le.mp hw
  have hy' := (abs_le.mp (shift_sum m q y)).1
  rw [sub_div' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hqr hp.le]

end FareyFourthMoment
