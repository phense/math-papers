-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Doubling
import Mathlib.Tactic

/-!
# Comparing increments from a rational center

Hermite's formula counts the jumps over a full period at fixed drift. Only
changes of the drift within a block can contribute to the error.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Finset

private def crosses (x z : ℝ) : ℝ := z + saw x - saw (x + z)

private theorem crosses_mono (x : ℝ) {v w : ℝ} (h : v ≤ w) :
    crosses x v ≤ crosses x w := by
  unfold crosses
  linarith [saw_step (add_le_add_right h x)]

private theorem crosses_pos (x : ℝ) {v : ℝ} (h : 0 ≤ v) : 0 ≤ crosses x v := by
  simpa [crosses] using crosses_mono x h

private theorem crosses_le {v : ℝ} : crosses 0 v ≤ v := by
  unfold crosses saw
  simp only [Int.fract_zero,zero_add]
  linarith [Int.fract_nonneg v]

private theorem crosses_grid {a q : ℕ} (hq : 0 < q) (ha : Nat.Coprime a q)
    (l : ℕ) (v : ℝ) :
    ∑ j ∈ range q, crosses ((↑(l+j+1) : ℝ)*(a/(q : ℝ))) (v/q) = crosses 0 v := by
  let z := ((l : ℝ)+1)*a/q
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  have he (w : ℝ) :
      ∑ j ∈ range q, saw (↑(l+j+1)*((a : ℝ)/q) + w/q) = saw w := by
    have hu := saw_grid (z+w/q) hq ha
    rw [show (q : ℝ)*(z+w/q) = w + ↑((l+1)*a : ℕ) by dsimp [z]; push_cast; field_simp; ring,
      saw_period] at hu
    refine (sum_congr rfl fun j _ ↦ ?_).trans hu
    dsimp [z]
    push_cast
    ring_nf
  have h₀ := he 0
  simp only [zero_div,add_zero] at h₀
  unfold crosses
  rw [sum_sub_distrib,sum_add_distrib,he v,h₀,sum_const,card_range,nsmul_eq_mul,
    mul_div_cancel₀ _ hp.ne',zero_add]

private def events (a q : ℕ) (y : ℝ) (i : ℕ) :=
  crosses (((i : ℝ)+1)*(a/(q : ℝ))) (((i : ℝ)+1)*y/q)

private def targetEvents (q : ℕ) (y : ℝ) (i : ℕ) :=
  crosses 0 (((i : ℝ)+1)*y) / q

private theorem event_window {a q : ℕ} (hq : 0 < q) (ha : Nat.Coprime a q)
    {y : ℝ} (hy : 0 ≤ y) {l m : ℕ} (hm : m ≤ q) :
    let j := ∑ k ∈ range m, events a q y (l+k)
    let e := ∑ k ∈ range m, targetEvents q y (l+k)
    |j-e| ≤ crosses 0 (↑(l+m)*y) - (if m = q then crosses 0 ((l : ℝ)*y) else 0) := by
  let f (v : ℝ) (k : ℕ) := crosses (↑(l+k+1)*((a : ℝ)/q)) (v/q)
  let u := crosses 0 (↑(l+m)*y)
  have he (v : ℝ) : ∑ j ∈ range q, f v j = crosses 0 v := crosses_grid hq ha l v
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  have hu : 0 ≤ u := crosses_pos _ (by positivity)
  have ht (k : ℕ) (hk : k ∈ range m) :
      (l : ℝ)*y ≤ ((↑(l+k) : ℝ)+1)*y ∧ ((↑(l+k) : ℝ)+1)*y ≤ ↑(l+m)*y := by
    constructor <;> apply mul_le_mul_of_nonneg_right _ hy
    · push_cast; linarith [(Nat.cast_nonneg (α := ℝ) k)]
    · exact_mod_cast Nat.add_le_add_left (mem_range.mp hk) l
  have hj : ∑ k ∈ range m, events a q y (l+k) ≤ u := by
    refine (sum_le_sum (g := f (↑(l+m)*y)) ?_).trans ?_
    · intro k hk
      simp only [events,f,Nat.cast_add_one]
      exact crosses_mono _ (div_le_div_of_nonneg_right (ht k hk).2 hp.le)
    · rw [show u = ∑ k ∈ range q, f (↑(l+m)*y) k from (he _).symm]
      exact sum_le_sum_of_subset_of_nonneg (range_mono hm)
        (fun _ _ _ ↦ crosses_pos _ (by positivity))
  have hk : ∑ k ∈ range m, targetEvents q y (l+k) ≤ u := by
    refine (sum_le_sum (g := fun _ ↦ u / q) fun k h ↦
      div_le_div_of_nonneg_right (crosses_mono _ (ht k h).2) hp.le).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ q by exact_mod_cast hm)
      (div_nonneg hu hp.le)).trans_eq (mul_div_cancel₀ u hp.ne')
  dsimp only
  rw [abs_le]
  split
  next h =>
    subst m
    have hl : crosses 0 (l*y) ≤ ∑ k ∈ range q, events a q y (l+k) := by
      rw [← he]
      refine sum_le_sum fun k h ↦ ?_
      simp only [events,f,Nat.cast_add_one]
      exact crosses_mono _ (div_le_div_of_nonneg_right (ht k h).1 hp.le)
    have hr : crosses 0 (l*y) ≤ ∑ k ∈ range q, targetEvents q y (l+k) := by
      refine le_trans ?_ (sum_le_sum (f := fun _ ↦ crosses 0 (l*y)/q)
        (fun k h ↦ div_le_div_of_nonneg_right (crosses_mono _ (ht k h).1) hp.le))
      rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']
    dsimp [u] at hj hk
    constructor <;> linarith
  next =>
    have hl : 0 ≤ ∑ k ∈ range m, events a q y (l+k) :=
      sum_nonneg fun _ _ ↦ crosses_pos _ (by positivity)
    have hr : 0 ≤ ∑ k ∈ range m, targetEvents q y (l+k) :=
      sum_nonneg fun _ _ ↦ div_nonneg (crosses_pos _ (by positivity)) hp.le
    dsimp [u] at hj hk
    constructor <;> linarith

private theorem event_error {a q : ℕ} (hq : 0 < q) (ha : Nat.Coprime a q)
    {y : ℝ} (hy : 0 ≤ y) (m : ℕ) :
    |(∑ k ∈ range m, events a q y k) - ∑ k ∈ range m, targetEvents q y k| ≤
      crosses 0 (m * y) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases lt_or_ge m q with hm | hm
    · simpa [hm.ne] using
        event_window hq ha hy (l := 0) hm.le
    let l := m-q
    have hl : l+q = m := Nat.sub_add_cancel hm
    have hi := ih l (by omega)
    have hw := event_window hq ha hy (l := l) (le_refl q)
    simp only [ite_true] at hw
    rw [← hl,sum_range_add,sum_range_add,add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add hi hw).trans_eq (by ring))

theorem rational_increments {a q : ℕ} (hq : 0 < q) (ha : Nat.Coprime a q)
    {y : ℝ} (hy : 0 ≤ y) (m : ℕ) :
    |fractions m ((a+y)/q) - fractions m ((a : ℝ)/q) - fractions m y / q| ≤ m*y := by
  have he := (event_error hq ha hy m).trans crosses_le
  rw [fractions,fractions,fractions,SecondMoment.sum_Icc_one_eq_sum_range,
    SecondMoment.sum_Icc_one_eq_sum_range,SecondMoment.sum_Icc_one_eq_sum_range,
    sum_div,← sum_sub_distrib,← sum_sub_distrib]
  have hid (i : ℕ) :
      Int.fract (↑(i+1) * ((a+y)/q)) - Int.fract (↑(i+1) * ((a : ℝ)/q)) -
        Int.fract (↑(i+1)*y)/q = -(events a q y i-targetEvents q y i) := by
    unfold events targetEvents crosses saw
    rw [Nat.cast_add_one,Int.fract_zero,zero_add,
      show ((i : ℝ)+1)*((a+y)/q) = ((i : ℝ)+1)*(a/q)+((i : ℝ)+1)*y/q by ring]
    ring
  simp_rw [hid]
  rw [sum_neg_distrib,abs_neg,sum_sub_distrib]
  exact he

open scoped ArithmeticFunction.Moebius

/-- All orders, including exact jumps. No arithmetic hypothesis is needed. -/
theorem U_increment {N a q : ℕ} (hN : 1 ≤ N) (hq : 0 < q) (ha : Nat.Coprime a q)
    (haq : a < q) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |U N ((a+y)/q) - U N ((a : ℝ)/q) - U N y / q| ≤ y*(1+Real.log N) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  have hh : (a : ℝ)+1 ≤ q := by exact_mod_cast haq
  have hy₀ := hy.1
  have h (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      U N x = -(∑ d ∈ Icc 1 N, (μ d : ℝ)*fractions (N/d) x) / N := by
    rw [U,Rat.fareyDiscrepancy_eq_neg_sum_moebius_fract N hx.1 hx.2]
    rfl
  rw [h _ ⟨by positivity, (div_le_one hp).mpr (by linarith [hy.2])⟩,
    h _ ⟨by positivity, (div_le_one hp).mpr (by linarith)⟩, h y hy, div_right_comm _ (N : ℝ) (q : ℝ),
    ← sub_div,← sub_div,neg_div,show ∀ x z v : ℝ, -x - -z - -v = -(x-z-v) by intros; ring,
    abs_div,abs_neg,abs_of_pos hn]
  rw [div_le_iff₀ hn,sum_div,← sum_sub_distrib,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ Icc 1 N, (N : ℝ)*y*(1/(d : ℝ)) := by
      refine sum_le_sum fun d hd ↦ ?_
      rw [mul_div_assoc,← mul_sub,← mul_sub,abs_mul]
      have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      refine (mul_le_mul hμ (rational_increments hq ha hy₀ (N/d)) (abs_nonneg _) zero_le_one).trans ?_
      rw [one_mul]
      exact (mul_le_mul_of_nonneg_right (div_nat_le N d (mem_Icc.mp hd).1) hy₀).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (harmonic_prefix N) (by positivity : 0 ≤ (N : ℝ)*y)).trans_eq
        (by ring)

end FareyFourthMoment
