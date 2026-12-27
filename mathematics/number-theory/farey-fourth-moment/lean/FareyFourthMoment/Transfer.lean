-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Truncation
import Mathlib.Tactic

/-!
# Transferring the discrepancy to zero
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Finset
open scoped ArithmeticFunction.Moebius

/-- Cost of transferring the retained part of the expansion. -/
theorem cut_transfer (N B : ℕ) {a q : ℕ} (hq : 0 < q) (ha : Nat.Coprime a q)
    {x y : ℝ} (hxy : (q : ℝ) * x = a + y) (hy : 0 ≤ y) :
    |cut N B x - cut N B y / q| ≤ B * (2 * q + (N : ℝ) * y) := by
  unfold cut
  rw [sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Icc 1 B, (2 * q + (N : ℝ) * y) := by
      apply sum_le_sum
      intro d _
      have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      rw [mul_div_assoc, ← mul_sub, abs_mul]
      calc
        _ ≤ 1 * (2 * q + ((N/d : ℕ) : ℝ) * y) :=
          mul_le_mul hμ (rotation_transfer _ hq ha hxy hy) (abs_nonneg _) zero_le_one
        _ ≤ _ := by
          rw [one_mul]
          gcongr; exact Nat.div_le_self N d
    _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

/-- Saving obtained from the exponent 3/5 in Littlewood's bound. -/
def saving (R : ℝ) := R ^ (-(4/15 : ℝ))

theorem saving_pos {R : ℝ} (hr : 0 < R) : 0 < saving R := Real.rpow_pos_of_pos hr _

theorem inv_le_saving {R : ℝ} (hr : 1 ≤ R) : 1 / R ≤ saving R := by
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)

theorem Control.tiny (b : Control) {N : ℕ} {R : ℝ} (hr : 1 ≤ R) (hrN : R ≤ N) :
    1 / (N : ℝ) ≤ b.C * saving R := by
  have hp := lt_of_lt_of_le zero_lt_one hr
  exact ((one_div_le_one_div_of_le hp hrN).trans (inv_le_saving hr)).trans
    (le_mul_of_one_le_left (saving_pos hp).le b.ge)

private lemma Control.cut_error (b : Control) {N B : ℕ} (hN : 1 ≤ N)
    {R x : ℝ} (hr : 1 ≤ R) (hrN : R ≤ N) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hb : R ^ (2/3 : ℝ) ≤ B) :
    |U N x + cut N B x / N| ≤ 3 * b.C * saving R := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hrp : 0 < R := by linarith
  have hcp := b.pos
  have hb' : (1 : ℝ) ≤ B := (Real.one_le_rpow hr (by norm_num)).trans hb
  have hle : (B : ℝ) ^ (-(2/5 : ℝ)) ≤ saving R := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hb (by norm_num : -(2/5 : ℝ) ≤ 0)).trans_eq ?_
    rw [← Real.rpow_mul hrp.le, show (2/3 : ℝ) * -(2/5) = -(4/15) by norm_num]
    rfl
  have hh : |(Rat.fareyDiscrepancy N x + 1/2 + cut N B x) / N| ≤ 5/2 * b.C * saving R := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    refine (b.tail hN (by exact_mod_cast hb') hx).trans ?_
    rw [mul_right_comm (5/2 * b.C)]
    gcongr
  have ht := b.tiny hr hrN
  rw [U, show Rat.fareyDiscrepancy N x / (N : ℝ) + cut N B x / N =
      (Rat.fareyDiscrepancy N x + 1/2 + cut N B x) / N - (1 / (N : ℝ)) / 2 by ring, abs_le]
  obtain ⟨hl, hu⟩ := abs_le.mp hh
  constructor <;> linarith [show 0 ≤ 1 / (N : ℝ) by positivity]

/-- One estimate on every rational window. In particular, the range is not fixed in q or in Ny. -/
theorem Control.transfer (b : Control) {N a q : ℕ} {R x y : ℝ}
    (hr : 1 ≤ R) (hrN : R ≤ N) (hq : 0 < q) (ha : Nat.Coprime a q)
    (hqR : (q : ℝ) ≤ N / R) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hxy : (q : ℝ) * x = a + y) (hy : 0 ≤ y) (hyR : y ≤ 1 / R) :
    |U N x - U N y / q| ≤ 12 * b.C * saving R := by
  let B := ⌈R ^ (2/3 : ℝ)⌉₊
  have hn : (1 : ℝ) ≤ N := hr.trans hrN
  have hN : 1 ≤ N := by exact_mod_cast hn
  have hp : (0 : ℝ) < N := by linarith
  have hrp : 0 < R := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hcp := b.pos
  have hs := saving_pos hrp
  have hb : R ^ (2/3 : ℝ) ≤ B := Nat.le_ceil _
  have hb' : (B : ℝ) ≤ 2 * R ^ (2/3 : ℝ) := by
    have hc : (B : ℝ) < R ^ (2/3 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [Real.one_le_rpow hr (by norm_num : (0 : ℝ) ≤ 2/3)]
  have he : |(cut N B x - cut N B y / q) / N| ≤ 6 * b.C * saving R := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    refine (cut_transfer N B hq ha hxy hy).trans ?_
    calc
      _ ≤ 2 * R ^ (2/3 : ℝ) * (2 * (N / R) + (N : ℝ) * (1/R)) := by gcongr
      _ = 6 * R ^ (2/3 - 1 : ℝ) * N := by
        rw [Real.rpow_sub hrp, Real.rpow_one]; ring
      _ ≤ 6 * saving R * N := by
        unfold saving
        gcongr; norm_num
      _ ≤ 6 * b.C * saving R * N := by gcongr; linarith [b.ge]
  have hx' := b.cut_error hN hr hrN hx hb
  have hy' : |(U N y + cut N B y / N) / q| ≤ 3 * b.C * saving R := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < q)]
    exact (div_le_self (abs_nonneg _) hq1).trans
      (b.cut_error hN hr hrN ⟨hy, hyR.trans (one_div_le_one_div_of_le zero_lt_one hr |>.trans_eq
        (div_one (1 : ℝ)))⟩ hb)
  obtain ⟨hx0, hx1⟩ := abs_le.mp hx'
  obtain ⟨hy0, hy1⟩ := abs_le.mp hy'
  obtain ⟨hl, hu⟩ := abs_le.mp he
  rw [show U N x - U N y / q = U N x + cut N B x / N -
      (U N y + cut N B y / N) / q - (cut N B x - cut N B y / q) / N by ring, abs_le]
  constructor <;> linarith

end FareyFourthMoment
