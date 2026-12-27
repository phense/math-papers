-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Doubling
public import FareyFourthMoment.Minor
import Mathlib.Tactic

/-!
# Keeping the harmonic sum in the transfer

Two different truncation lengths will bound the height error itself and
that error divided by the denominator.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Finset PaperLib.ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem fine_cut_transfer (N B : ℕ) {a q : ℕ} (hq : 0 < q) (ha : Nat.Coprime a q)
    {x y : ℝ} (hxy : (q : ℝ) * x = a + y) (hy : 0 ≤ y) :
    |cut N B x - cut N B y / q| ≤ 2 * q * (B : ℝ) + N * y * (1 + Real.log B) := by
  rw [cut,cut,sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ Icc 1 B, (2 * q + (N : ℝ)*y*(1/(d : ℝ))) := by
      refine sum_le_sum fun d hd ↦ ?_
      have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      rw [mul_div_assoc, ← mul_sub, abs_mul]
      refine (mul_le_mul hμ (rotation_transfer _ hq ha hxy hy) (abs_nonneg _) zero_le_one).trans ?_
      rw [one_mul]
      refine add_le_add_right ?_ _
      exact (mul_le_mul_of_nonneg_right (div_nat_le N d (mem_Icc.mp hd).1) hy).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
        mul_comm (B : ℝ), ← mul_sum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (harmonic_prefix _) (by positivity)) _

structure Fast where
  r : ℝ
  lo : 1/6 ≤ r
  hi : r ≤ 1/3
  C : ℝ
  ge : 1 ≤ C
  bound : ∀ n : ℕ, |mertens (n : ℝ)| ≤ C * (n : ℝ)^(1 - 3*r/2)
  uniform : ∀ {N : ℕ}, 1 ≤ N → ∀ {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → |U N x| ≤ 4*C

theorem Fast.pos (b : Fast) : 0 < b.C := zero_lt_one.trans_le b.ge
theorem Fast.r_pos (b : Fast) : 0 < b.r := lt_of_lt_of_le (by norm_num) b.lo

theorem fast_of_rh (rh : RiemannHypothesis) {r : ℝ} (hl : 1/6 ≤ r) (hr : r < 1/3) :
    ∃ b : Fast, b.r = r := by
  obtain ⟨u⟩ := control_of_rh rh
  obtain ⟨K,_,hk⟩ := (ArithmeticFunction.riemannHypothesis_iff_norm_mertens_le.mp rh)
    (1/2 - 3*r/2) (by linarith)
  refine ⟨⟨r,hl,hr.le,max u.C K,u.ge.trans (le_max_left _ _),?_,?_⟩,rfl⟩
  · intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow (by linarith : 1 - 3*r/2 ≠ 0)]
    have he := hk n (by exact_mod_cast hn)
    rw [show (1/2:ℝ) + (1/2 - 3*r/2) = 1 - 3*r/2 by ring] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro n hn x hx
    exact (u.uniform hn hx).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))

theorem log_cost {n y : ℝ} (hn : 1 ≤ n) (hy : y ≤ n^(-(1/2 : ℝ))) :
    y * (1 + Real.log n) ≤ 7 * n^(-(1/3 : ℝ)) := by
  have hp := zero_lt_one.trans_le hn
  have hh : 1 + Real.log n ≤ 7*n^(1/6 : ℝ) := by
    linarith [Real.one_le_rpow hn (by norm_num : (0 : ℝ) ≤ 1/6),
      Real.log_le_rpow_div hp.le (by norm_num : (0 : ℝ) < 1/6)]
  refine (mul_le_mul hy hh (by linarith [Real.log_nonneg hn]) (by positivity)).trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_add hp]
  norm_num

private theorem Fast.cut_error (b : Fast) {N B : ℕ} (hN : 1 ≤ N)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : (N : ℝ)^u ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |U N x + cut N B x / N| ≤ 5*b.C * (N : ℝ)^(-(3*b.r/2)*u) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := by linarith
  have hc := b.pos
  have ha : 1/4 ≤ 3*b.r/2 := by linarith [b.lo]
  have ha' : 3*b.r/2 ≤ 1 := by linarith [b.hi]
  have hα : 0 < 3*b.r/2 := by linarith
  have hb' : (1 : ℝ) ≤ B := (Real.one_le_rpow hn hu).trans hb
  have hs : (B : ℝ)^(-(3*b.r/2)) ≤ (N : ℝ)^(-(3*b.r/2)*u) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hb (neg_nonpos.mpr hα.le)).trans_eq ?_
    rw [← Real.rpow_mul hp.le,mul_comm u]
  have hdiv : b.C / (3*b.r/2) ≤ 4*b.C := by
    rw [div_le_iff₀ hα]
    nlinarith
  have h₁ : 1 / (N : ℝ) ≤ b.C * (N : ℝ)^(-(3*b.r/2)*u) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hn (by nlinarith)).trans
      (le_mul_of_one_le_left (by positivity) b.ge)
  have he : |(Rat.fareyDiscrepancy N x + 1/2 + cut N B x) / N| ≤
      4*b.C * (N : ℝ)^(-(3*b.r/2)*u) := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    refine (power_tail hα ha' hc.le b.bound hN (by exact_mod_cast hb') hx).trans ?_
    rw [mul_right_comm (4*b.C)]
    gcongr
  rw [U, show Rat.fareyDiscrepancy N x / (N : ℝ) + cut N B x / N =
    (Rat.fareyDiscrepancy N x + 1/2 + cut N B x) / N - (1 / (N : ℝ)) / 2 by ring, abs_le]
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,
    show 0 ≤ 1/(N : ℝ) by positivity]

theorem Fast.transfer (b : Fast) {N a q : ℕ} (hN : 1 ≤ N) (hq : 0 < q)
    (ha : Nat.Coprime a q) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hxy : (q : ℝ) * x = a + y) (hy : 0 ≤ y) (hy' : y ≤ (N : ℝ)^(-(1/2 : ℝ)))
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    |U N x - U N y / q| ≤ 10*b.C * (N : ℝ)^(-(3*b.r/2)*u) +
      4*q*(N : ℝ)^(u-1) + 7*(N : ℝ)^(-(1/3 : ℝ)) := by
  let B := ⌈(N : ℝ)^u⌉₊
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hcp := b.pos
  have hb : (N : ℝ)^u ≤ B := Nat.le_ceil _
  have hb0 : (1 : ℝ) ≤ B := (Real.one_le_rpow hn hu).trans hb
  have hb' : (B : ℝ) ≤ 2 * (N : ℝ)^u := by
    have hc : (B : ℝ) < (N : ℝ)^u + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [Real.one_le_rpow hn hu]
  have hbN : (B : ℝ) ≤ N := by
    apply Nat.cast_le.mpr
    exact Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le hn hu').trans_eq (Real.rpow_one _))
  have hy1 : y ≤ 1 := hy'.trans (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num))
  have he : |(cut N B x - cut N B y / q) / N| ≤ 4*q*(N : ℝ)^(u-1) +
      7*(N : ℝ)^(-(1/3 : ℝ)) := by
    rw [abs_div,abs_of_pos hp]
    refine (div_le_div_of_nonneg_right (fine_cut_transfer N B hq ha hxy hy) hp.le).trans ?_
    rw [add_div]
    refine add_le_add ?_ ?_
    · refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ 2*(q : ℝ))) hp.le).trans_eq ?_
      rw [Real.rpow_sub hp,Real.rpow_one]
      ring
    · rw [mul_assoc, mul_div_cancel_left₀ _ hp.ne']
      exact (mul_le_mul_of_nonneg_left (add_le_add_right
        (Real.log_le_log (by linarith) hbN) _) hy).trans (log_cost hn hy')
  have hx' := b.cut_error hN hu hu' hb hx
  have hy'' : |(U N y + cut N B y / N) / q| ≤ 5*b.C * (N : ℝ)^(-(3*b.r/2)*u) := by
    rw [abs_div,Nat.abs_cast]
    exact (div_le_self (abs_nonneg _) hq1).trans (b.cut_error hN hu hu' hb ⟨hy,hy1⟩)
  rw [show U N x - U N y / q = U N x + cut N B x / N -
      (U N y + cut N B y / N) / q - (cut N B x - cut N B y / q) / N by ring, abs_le]
  constructor <;> linarith [(abs_le.mp hx').1, (abs_le.mp hx').2,
    (abs_le.mp hy'').1,(abs_le.mp hy'').2,(abs_le.mp he).1,(abs_le.mp he).2]

end FareyFourthMoment
