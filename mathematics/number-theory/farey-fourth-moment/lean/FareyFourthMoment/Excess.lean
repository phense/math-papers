-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Spread
public import FareyFourthMoment.ProfileIncrements
import Mathlib.Tactic

/-!
# One-sided comparison with the moving profile

The positive part of the density excess is controlled by the true second
moment. This avoids any estimate for the sum of profile energies over cells.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter Topology MeasureTheory Set

variable {N : ℕ} {S : ℝ}

theorem Fast.profile_bound (b : Fast) {t : ℝ} (ht : 0 ≤ t) : |F t| ≤ 4 * b.C := by
  refine le_of_tendsto (profile_limit ht).abs ?_
  filter_upwards [eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop t)] with n hn htn
  exact b.uniform hn ⟨by positivity,div_le_one_of_le₀ htn (Nat.cast_nonneg _)⟩

private theorem Fast.wide_error (b : Fast) (w : Wide N S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) :
    |U N (t/N) - F t| ≤ 28*(N : ℝ)^(-b.r) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast w.frame.hn
  have hp := zero_lt_one.trans_le hn
  have hy := (div_le_div_of_nonneg_right ht.2 (Nat.cast_nonneg N)).trans w.width
  have hl : 1+Real.log (4*(N : ℝ)) ≤ 4*(1+Real.log N) := by
    rw [Real.log_mul (by norm_num) hp.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4),Real.log_nonneg hn]
  refine (profile_error w.frame.hn ht.1 (ht.2.trans w.frame.le)).trans
    ((mul_le_mul_of_nonneg_left hl (div_nonneg ht.1 hp.le)).trans ?_)
  rw [mul_left_comm]
  have hr := Real.rpow_le_rpow_of_exponent_le hn (by linarith [b.hi] : -(1/3 : ℝ) ≤ -b.r)
  linarith [log_cost hn hy]

theorem Fast.profile_square (b : Fast) (w : Wide N S) {i : Index} (hi : i ∈ windowsAt S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) :
    |U N (point N i t)^2 - (F t / i.1)^2| ≤ 1500*b.C^2*(N : ℝ)^(-b.r) := by
  have hc := b.pos
  have hq : (1 : ℝ) ≤ i.1 := by exact_mod_cast (w.frame.mem_windows.mp hi).1
  let a := U N (t/N) / i.1
  let c := F t / i.1
  have ha : |a| ≤ 4*b.C := by
    unfold a
    rw [abs_div,Nat.abs_cast]
    exact (div_le_self (abs_nonneg _) hq).trans (b.uniform w.frame.hn
      ⟨div_nonneg ht.1 (by positivity),div_le_one_of_le₀ (ht.2.trans w.frame.le) (by positivity)⟩)
  have hc' : |c| ≤ 4*b.C := by
    unfold c
    rw [abs_div,Nat.abs_cast]
    exact (div_le_self (abs_nonneg _) hq).trans (b.profile_bound ht.1)
  have hd : |a-c| ≤ 28*(N : ℝ)^(-b.r) := by
    unfold a c
    rw [← sub_div,abs_div,Nat.abs_cast]
    exact (div_le_self (abs_nonneg _) hq).trans (b.wide_error w ht)
  have he : |a^2-c^2| ≤ 224*b.C^2*(N : ℝ)^(-b.r) := by
    rw [show a^2-c^2 = (a-c)*(a+c) by ring,abs_mul]
    refine (mul_le_mul hd ((abs_add_le a c).trans (add_le_add ha hc')) (abs_nonneg _)
      (by positivity)).trans ?_
    have hl : b.C ≤ b.C^2 := by nlinarith [b.ge]
    rw [show 28*(N : ℝ)^(-b.r) * (4*b.C+4*b.C) = 224*b.C*(N : ℝ)^(-b.r) by ring]
    gcongr
  refine (abs_sub_le _ (a^2) _).trans ((add_le_add (b.window_square w hi ht) he).trans ?_)
  linarith [show 0 ≤ b.C^2*(N : ℝ)^(-b.r) by positivity]

theorem excess_fourth {u v A : ℝ} (ha : 0 ≤ A) (he : u^2-v^2 ≤ A) :
    |u^4-v^4| + (u^4-v^4) ≤ 4*A*u^2 := by
  rw [← le_sub_iff_add_le,abs_le]
  constructor
  · linarith only [show 0 ≤ A*u^2 by positivity]
  · nlinarith only [sq_nonneg (u^2-v^2),mul_le_mul_of_nonneg_right he (sq_nonneg u)]

theorem Fast.excess (b : Fast) (w : Wide N S) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |U N x ^ 4 - spread N S x| + (U N x ^ 4 - spread N S x) ≤
      6000*b.C^2*(N : ℝ)^(-b.r)*U N x ^ 2 := by
  have hc := b.pos
  rw [show 6000*b.C^2*(N : ℝ)^(-b.r) = 4*(1500*b.C^2*(N : ℝ)^(-b.r)) by ring]
  by_cases h : x ∈ arcsAt N S
  · obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp h
    have ht := w.frame.cell_iff hi |>.mp he
    have hh := b.profile_square w hi (Ioo_subset_Icc_self ht)
    rw [w.frame.point_coord hi] at hh
    rw [w.spread_cell hi he]
    exact excess_fourth (by positivity) (abs_le.mp hh).2
  · rw [spread_off h,show (0:ℝ) = 0^4 by norm_num]
    apply excess_fourth (by positivity)
    linarith [b.outside_square w ⟨hx,h⟩,show 0 ≤ b.C^2*(N : ℝ)^(-b.r) by positivity]

end FareyFourthMoment
