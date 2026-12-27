-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.FineCut
import Mathlib.Tactic

/-!
# A uniform approximation for squares on Dirichlet windows

Write E for the transfer error. The short cut controls E². The long
cut controls E/q. The bound for the square requires both quantities.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Set

theorem Fast.short_cut (b : Fast) {N a q : ℕ} (hN : 1 ≤ N) (hq : 0 < q)
    (ha : Nat.Coprime a q) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hxy : (q : ℝ) * x = a + y) (hy : 0 ≤ y) (hy' : y ≤ (N : ℝ)^(-(1/2 : ℝ)))
    (hq' : (q : ℝ) ≤ 3*(N : ℝ)^(1/2 : ℝ)) :
    |U N x - U N y / q| ≤ 30*b.C * (N : ℝ)^(-b.r/2) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp := zero_lt_one.trans_le hn
  have hc := b.pos
  have he := b.transfer hN hq ha hx hxy hy hy' (u := 1/3) (by norm_num) (by norm_num)
  rw [show -(3*b.r/2)*(1/3) = -b.r/2 by ring] at he
  have h₁ : 4*q*(N : ℝ)^(1/3-1 : ℝ) ≤ 12*(N : ℝ)^(-b.r/2) := by
    calc
      _ ≤ 4*(3*(N : ℝ)^(1/2 : ℝ))*(N : ℝ)^(1/3-1 : ℝ) := by gcongr
      _ = 12*(N : ℝ)^(1/2+(1/3-1) : ℝ) := by rw [Real.rpow_add hp]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn
        (by linarith [b.hi])) (by norm_num)
  have h₂ : (N : ℝ)^(-(1/3 : ℝ)) ≤ (N : ℝ)^(-b.r/2) :=
    Real.rpow_le_rpow_of_exponent_le hn (by linarith [b.hi])
  have h₃ := le_mul_of_one_le_left (by positivity : 0 ≤ (N : ℝ)^(-b.r/2)) b.ge
  exact he.trans (by linarith [show 0 ≤ (N : ℝ)^(-b.r/2) by positivity])

theorem Fast.long_cut (b : Fast) {N a q : ℕ} (hN : 1 ≤ N) (hq : 0 < q)
    (ha : Nat.Coprime a q) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hxy : (q : ℝ) * x = a + y) (hy : 0 ≤ y) (hy' : y ≤ (N : ℝ)^(-(1/2 : ℝ))) :
    |U N x - U N y / q| / q ≤ 21*b.C * (N : ℝ)^(-b.r) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hc := b.pos
  have he := b.transfer hN hq ha hx hxy hy hy' (u := 2/3) (by norm_num) (by norm_num)
  rw [show -(3*b.r/2)*(2/3) = -b.r by ring, show (2/3-1 : ℝ) = -(1/3) by norm_num] at he
  have hs : (N : ℝ)^(-(1/3 : ℝ)) ≤ (N : ℝ)^(-b.r) :=
    Real.rpow_le_rpow_of_exponent_le hn (by linarith [b.hi])
  refine (div_le_div_of_nonneg_right he (by positivity)).trans ?_
  rw [add_div, add_div, mul_right_comm (4:ℝ), mul_div_cancel_right₀ _ (by positivity : (q : ℝ) ≠ 0)]
  refine (add_le_add (add_le_add_left (div_le_self (by positivity) hq1) _)
    (div_le_self (by positivity) hq1)).trans ?_
  nlinarith [le_mul_of_one_le_left (by positivity : 0 ≤ (N : ℝ)^(-b.r)) b.ge]

theorem Fast.right_square (b : Fast) {N a q : ℕ} (hN : 1 ≤ N) (hq : 0 < q)
    (ha : Nat.Coprime a q) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hxy : (q : ℝ) * x = a + y) (hy : 0 ≤ y) (hy' : y ≤ (N : ℝ)^(-(1/2 : ℝ)))
    (hq' : (q : ℝ) ≤ 3*(N : ℝ)^(1/2 : ℝ)) :
    |U N x ^ 2 - (U N y / q)^2| ≤ 1100*b.C^2 * (N : ℝ)^(-b.r) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hc := b.pos
  have hv := b.uniform hN ⟨hy,hy'.trans (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num))⟩
  let e := U N x - U N y / q
  have he : |e| ^ 2 ≤ 900*b.C^2 * (N : ℝ)^(-b.r) := by
    refine (pow_le_pow_left₀ (abs_nonneg _) (b.short_cut hN hq ha hx hxy hy hy' hq') 2).trans_eq ?_
    rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg N),
      show -b.r/2 * (2 : ℕ) = -b.r by push_cast; ring]
    ring
  have hd := b.long_cut hN hq ha hx hxy hy hy'
  have hu : |(e / q) * (2*U N y)| ≤ 21*b.C * (N : ℝ)^(-b.r) * (2*(4*b.C)) := by
    rw [abs_mul,abs_mul,abs_div,Nat.abs_cast,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul hd (mul_le_mul_of_nonneg_left hv (by norm_num)) (by positivity) (by positivity)
  rw [show U N x ^ 2 - (U N y / q)^2 = e^2 + e/q * (2*U N y) by dsimp [e]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_pow]
  exact (add_le_add he hu).trans (by nlinarith [show 0 ≤ b.C^2 * (N : ℝ)^(-b.r) by positivity])

theorem Fast.reflect_square (b : Fast) {N : ℕ} (hN : 1 ≤ N)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |U N x ^ 2 - U N (1-x) ^ 2| ≤ 8*b.C^2 * (N : ℝ)^(-b.r) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr := b.uniform hN ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  have hc := b.pos
  have hs : 1 / (N : ℝ) ≤ (N : ℝ)^(-b.r) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith [b.hi])
  rw [sq_sub_sq,abs_mul]
  have hu : |U N x - U N (1-x)| ≤ 8*b.C :=
    (abs_sub _ _).trans ((add_le_add (b.uniform hN hx) hr).trans_eq (by ring))
  have hl := (reflect_U hN hx).trans hs
  rw [add_comm] at hl
  have hl' : 8*b.C ≤ 8*b.C^2 := by nlinarith [b.ge]
  rw [mul_comm]
  exact mul_le_mul (hu.trans hl') hl (abs_nonneg _) (by positivity)

theorem Fast.square_transfer (b : Fast) {N a q : ℕ} (hN : 1 ≤ N) (hq : 0 < q)
    (ha : a ≤ q) (hcop : Nat.Coprime a q) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : |(q : ℝ)*x - a| ≤ (N : ℝ)^(-(1/2 : ℝ)))
    (hq' : (q : ℝ) ≤ 3*(N : ℝ)^(1/2 : ℝ)) :
    |U N x ^ 2 - (U N |(q : ℝ)*x - a| / q)^2| ≤ 1200*b.C^2 * (N : ℝ)^(-b.r) := by
  rcases le_total (a : ℝ) (q*x) with h | h
  · have he : (q : ℝ)*x = a + |(q : ℝ)*x - a| := by rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
    exact (b.right_square hN hq hcop hx he (abs_nonneg _) hy hq').trans
      (by gcongr; norm_num)
  · have he : (q : ℝ)*(1-x) = ((q-a : ℕ) : ℝ) + |(q : ℝ)*x - a| := by
      rw [Nat.cast_sub ha,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    have hh := b.right_square hN hq ((Nat.coprime_self_sub_left ha).mpr hcop)
      ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩ he (abs_nonneg _) hy hq'
    exact (abs_sub_le _ (U N (1-x)^2) _).trans
      ((add_le_add (b.reflect_square hN hx) hh).trans (by
        nlinarith [show 0 ≤ b.C^2 * (N : ℝ)^(-b.r) by positivity]))

end FareyFourthMoment
