-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.EndpointL4
public import FareyFourthMoment.Major
import Mathlib.Tactic

/-!
# Pointwise transfer at the critical exponent

The power bound at 3/4 is used only on the rational cells. The fourth-power
summability condition was needed for the complementary mass.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open PaperLib.ArithmeticFunction

structure Quarter where
  C : ℝ
  ge : 1 ≤ C
  bound : ∀ n : ℕ, |mertens (n : ℝ)| ≤ C * (n : ℝ) ^ (3/4 : ℝ)

theorem Quarter.pos (b : Quarter) : 0 < b.C := zero_lt_one.trans_le b.ge

theorem Quarter.tail (b : Quarter) {N B : ℕ} (hN : 1 ≤ N) (hB : 1 ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |Rat.fareyDiscrepancy N x + 1/2 + cut N B x| ≤
      4 * b.C * N * (B : ℝ)^(-(1/4 : ℝ)) := by
  have hm : ∀ n : ℕ, |mertens (n : ℝ)| ≤ b.C * (n : ℝ) ^ (1 - 1/4 : ℝ) := by
    rw [show (1 - 1/4 : ℝ) = 3/4 by norm_num]
    exact b.bound
  refine (power_tail (by norm_num : (0 : ℝ) < 1/4) (by norm_num) b.pos.le hm hN hB hx).trans_eq ?_
  ring

theorem Quarter.uniform (b : Quarter) {N : ℕ} (hN : 1 ≤ N)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : |U N x| ≤ 5 * b.C := by
  have he := b.tail hN le_rfl hx
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs := rotation_abs N x
  simp [cut] at he
  rw [U, abs_div, abs_of_pos (by linarith : (0 : ℝ) < N),
    div_le_iff₀ (by linarith : (0 : ℝ) < N), abs_le]
  constructor <;> nlinarith [b.ge, (abs_le.mp he).1, (abs_le.mp he).2,
    (abs_le.mp hs).1, (abs_le.mp hs).2]

theorem Quarter.tiny (b : Quarter) {N : ℕ} (hN : 1 ≤ N) :
    1 / (N : ℝ) ≤ b.C / H N ^ 3 := by
  have hp := H_pos hN
  have he : H N ^ 3 ≤ N :=
    (pow_le_pow_right₀ (H_ge hN) (by decide : 3 ≤ 16)).trans_eq (H_pow N)
  exact (one_div_le_one_div_of_le (by positivity) he).trans
    (div_le_div_of_nonneg_right b.ge (by positivity))

private theorem Quarter.cut_error (b : Quarter) {N : ℕ} (hN : 1 ≤ N)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |U N x + cut N ⌈H N ^ 12⌉₊ x / N| ≤ 5 * b.C / H N ^ 3 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hp := H_pos hN
  have hc := b.pos
  have hb : (1 : ℝ) ≤ ⌈H N ^ 12⌉₊ := (one_le_pow₀ (H_ge hN)).trans (Nat.le_ceil _)
  have he := b.tail hN (by exact_mod_cast hb : 1 ≤ ⌈H N ^ 12⌉₊) hx
  have hs : (⌈H N ^ 12⌉₊ : ℝ)^(-(1/4 : ℝ)) ≤ 1 / H N ^ 3 := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) (Nat.le_ceil (H N ^ 12))
      (by norm_num : -(1/4 : ℝ) ≤ 0)).trans_eq ?_
    rw [← Real.rpow_natCast (H N) 12, ← Real.rpow_mul hp.le,
      show ((12 : ℕ) : ℝ) * -(1/4) = -(↑(3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hp.le, Real.rpow_natCast, one_div]
  have hv : |(Rat.fareyDiscrepancy N x + 1/2 + cut N ⌈H N^12⌉₊ x) / N| ≤
      4 * b.C / H N ^ 3 := by
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
    exact he.trans ((mul_le_mul_of_nonneg_left hs (by positivity :
      0 ≤ 4 * b.C * N)).trans_eq (by ring))
  have ht := b.tiny hN
  rw [U, show Rat.fareyDiscrepancy N x / (N : ℝ) + cut N ⌈H N^12⌉₊ x / N =
    (Rat.fareyDiscrepancy N x + 1/2 + cut N ⌈H N^12⌉₊ x) / N - (1 / (N : ℝ))/2 by ring, abs_le]
  rw [abs_le] at hv
  have ht' : 0 ≤ 1/(N : ℝ) := by positivity
  simp only [div_eq_mul_inv] at ht hv ht' ⊢
  constructor <;> linarith

theorem Quarter.major_point (b : Quarter) {N : ℕ} (hN : 1 ≤ N)
    {i : Index} (hi : i ∈ windows N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (H N)) :
    |U N (point N i t) - wave i t| ≤ 27 * b.C / H N ^ 3 := by
  obtain ⟨hq,hqh,ha,hc⟩ := (mem_windows hN).mp hi
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hq' : (1 : ℝ) ≤ i.1 := by exact_mod_cast hq
  have hqp : (0 : ℝ) < i.1 := by linarith
  have hp := H_pos hN
  have hb := b.pos
  have ht0 := ht.1
  let B := ⌈H N ^ 12⌉₊
  let y := t/(N : ℝ)
  let x := ((i.2.1 : ℝ) + y) / i.1
  have hm : x ∈ Set.Icc (0 : ℝ) 1 := base_mem hN ha ht
  have hy : 0 ≤ y := div_nonneg ht.1 hn.le
  have hu : y ≤ 1 := div_le_one_of_le₀ (ht.2.trans (H_le hN)) hn.le
  have ht' : |(cut N B x - cut N B y / i.1) / N| ≤ 6 * b.C / H N^3 := by
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
    refine (cut_transfer N B hq hc (mul_div_cancel₀ _ hqp.ne') hy).trans ?_
    have hB : (B : ℝ) ≤ 2 * H N ^ 12 := by
      have hh : (B : ℝ) < H N ^ 12 + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith [one_le_pow₀ (H_ge hN) (n := 12)]
    have he : 2 * (i.1 : ℝ) + N * y ≤ 3 * H N := by
      rw [show (N : ℝ) * y = t from mul_div_cancel₀ _ hn.ne']
      linarith [ht.2]
    calc
      _ ≤ 2 * H N ^ 12 * (3 * H N) := mul_le_mul hB he (by positivity) (by positivity)
      _ = 6 / H N ^ 3 * N := by rw [← H_pow N]; field_simp; ring
      _ ≤ _ := by gcongr; linarith [b.ge]
  have hx : |U N x + cut N B x / N| ≤ 5 * b.C / H N ^ 3 := b.cut_error hN hm
  have hy' : |(U N y + cut N B y / N) / i.1| ≤ 5 * b.C / H N ^ 3 := by
    rw [abs_div, Nat.abs_cast]
    exact (div_le_self (abs_nonneg _) hq').trans (b.cut_error hN ⟨hy,hu⟩)
  have hz : |(U N y - F t) / i.1| ≤ 10 * b.C / H N ^ 3 := by
    rw [abs_div, Nat.abs_cast]
    refine ((div_le_self (abs_nonneg _) hq').trans (zero_arc hN ht)).trans ?_
    have hs := pow_le_pow_right₀ (H_ge hN) (by decide : 3 ≤ 4)
    gcongr
    linarith [b.ge]
  have hf : |U N (1-x) + U N x| ≤ b.C / H N ^ 3 := (reflect_U hN hm).trans (b.tiny hN)
  have he : |U N x - F t / i.1| ≤ 26 * b.C / H N ^ 3 := by
    rw [show U N x - F t / i.1 = (U N x + cut N B x / N) -
      (U N y + cut N B y / N)/i.1 - (cut N B x - cut N B y / i.1)/N + (U N y - F t)/i.1 by ring]
    rw [abs_le] at hx hy' ht' hz ⊢
    simp only [div_eq_mul_inv] at hx hy' ht' hz ⊢
    constructor <;> linarith
  rw [point_eq hN hi, wave]
  split
  · change |U N (1-x) - -(F t / i.1)| ≤ _
    rw [abs_le] at hf he ⊢
    simp only [div_eq_mul_inv] at hf he ⊢
    constructor <;> linarith
  · exact he.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

end FareyFourthMoment
