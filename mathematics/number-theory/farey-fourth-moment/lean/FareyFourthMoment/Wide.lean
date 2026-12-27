-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Squares
public import FareyFourthMoment.Integration
import Mathlib.Tactic

/-!
# One set of rescaled coordinates for two orders

For n = N and n = 2N the choice S = √N/2 satisfies 4 S² ≤ n ≤ 8 S².
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Set

structure Wide (n : ℕ) (S : ℝ) : Prop where
  ge : 1 ≤ S
  lo : 4*S^2 ≤ n
  hi : (n : ℝ) ≤ 8*S^2

theorem wide_pair {N : ℕ} (hN : 4 ≤ N) :
    ∃ S : ℝ, Wide N S ∧ Wide (2*N) S := by
  have hn : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hp := Real.sqrt_nonneg (N : ℝ)
  have he := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
  refine ⟨Real.sqrt N / 2,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> push_cast <;> nlinarith

variable {N : ℕ} {S : ℝ}

theorem Wide.frame (w : Wide N S) : Frame N S := by
  have hn : (1 : ℝ) ≤ N := by nlinarith [w.lo,w.ge]
  exact ⟨by exact_mod_cast hn,by linarith [w.ge],by nlinarith [w.ge,w.lo]⟩

theorem Wide.gap (w : Wide N S) : 2*S^2 < N := by nlinarith [w.lo,w.ge]

theorem Wide.sqrt (w : Wide N S) :
    S ≤ (N : ℝ)^(1/2 : ℝ) ∧ (N : ℝ)^(1/2 : ℝ) ≤ 3*S := by
  rw [← Real.sqrt_eq_rpow]
  have hp := Real.sqrt_nonneg (N : ℝ)
  have he := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
  constructor <;> nlinarith [w.lo,w.hi,w.ge]

theorem Wide.width (w : Wide N S) : S / N ≤ (N : ℝ)^(-(1/2 : ℝ)) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast w.frame.hn
  rw [div_le_iff₀ hp]
  exact w.sqrt.1.trans_eq (by
    rw [← Real.rpow_add_one hp.ne',show -(1/2 : ℝ)+1 = 1/2 by norm_num])

theorem Wide.denominator (w : Wide N S) : (N : ℝ)/S ≤ 3*(N : ℝ)^(1/2 : ℝ) := by
  have hs := w.frame.hp
  have hn := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
  have hu := w.sqrt.2
  rw [← Real.sqrt_eq_rpow] at hu ⊢
  rw [div_le_iff₀ hs]
  nlinarith [mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg (N : ℝ))]

theorem Wide.inv (w : Wide N S) (b : Fast) :
    1/S ≤ 3*(N : ℝ)^(-b.r) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast w.frame.hn
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast w.frame.hn
  have hs := w.frame.hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn
    (show -(1/2 : ℝ) ≤ -b.r by linarith [b.hi])) (by norm_num : (0 : ℝ) ≤ 3))
  rw [Real.rpow_neg hp.le,← div_eq_mul_inv,div_le_div_iff₀ hs (by positivity),one_mul]
  exact w.sqrt.2

theorem Wide.dist (w : Wide N S) (b : Fast) {i : Index} (hi : i ∈ windowsAt S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) :
    dist (point N i t) (center i) ≤ (N : ℝ)^(-b.r) := by
  exact ((w.frame.point_dist hi ht).trans w.width).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast w.frame.hn) (by linarith [b.hi]))

theorem Wide.shift (w : Wide N S) {i : Index} (hi : i ∈ windowsAt S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) :
    |(i.1 : ℝ) * point N i t - num i| = t / N := by
  have hq : (0 : ℝ) < i.1 := by exact_mod_cast (w.frame.mem_windows.mp hi).1
  have hp : (0 : ℝ) < N := by exact_mod_cast w.frame.hn
  have hh : 0 ≤ t / (N : ℝ) := div_nonneg ht.1 hp.le
  have he : (i.1 : ℝ) * (t / (i.1 * (N : ℝ))) = t/N := by field_simp
  unfold point center
  split
  · rw [mul_sub,mul_div_cancel₀ _ hq.ne',he,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hh]
  · rw [mul_add,mul_div_cancel₀ _ hq.ne',he,add_sub_cancel_left,abs_of_nonneg hh]

theorem Fast.window_square (b : Fast) (w : Wide N S) {i : Index} (hi : i ∈ windowsAt S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) :
    |U N (point N i t)^2 - (U N (t/N) / i.1)^2| ≤ 1200*b.C^2*(N : ℝ)^(-b.r) := by
  obtain ⟨hq,hqs,ha,_⟩ := w.frame.mem_windows.mp hi
  have hn : num i ≤ i.1 := by unfold num; split <;> omega
  have he : |(i.1 : ℝ)*point N i t - num i| ≤ (N : ℝ)^(-(1/2 : ℝ)) := by
    rw [w.shift hi ht]
    exact (div_le_div_of_nonneg_right ht.2 (by positivity)).trans w.width
  have hu := b.square_transfer w.frame.hn hq hn (w.frame.num_coprime hi)
    (w.frame.point_unit hi ht) he (by linarith [w.sqrt.1,w.ge])
  rwa [w.shift hi ht] at hu

theorem Fast.outside_square (b : Fast) (w : Wide N S) {x : ℝ} (hx : x ∈ restAt N S) :
    U N x ^ 2 ≤ 1400*b.C^2*(N : ℝ)^(-b.r) := by
  have hw := w.frame
  obtain ⟨a,q,hq,ha,hcop,hqs,he⟩ := dirichlet_window w.ge hw.le hx.1
  have hh := b.square_transfer hw.hn hq ha hcop hx.1 (he.le.trans w.width)
    (hqs.trans w.denominator)
  have hc := b.pos
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hw.hn
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hr : (U N |(q : ℝ)*x - a| / q)^2 ≤ 144*b.C^2*(N : ℝ)^(-b.r) := by
    rcases le_or_gt (q : ℝ) S with h | h
    · have h₀ := (hw.rest_away hx a q hq ha hcop h).resolve_right (not_le.mpr he)
      rw [h₀,sub_self,abs_zero,U,Rat.fareyDiscrepancy_zero_right,zero_div,zero_div,zero_pow (by decide : 2 ≠ 0)]
      positivity
    · have hv := b.uniform hw.hn ⟨abs_nonneg _,he.le.trans
        (div_le_one_of_le₀ hw.le (Nat.cast_nonneg _))⟩
      have hu : |U N |(q : ℝ)*x - a| / q| ≤ 12*b.C*(N : ℝ)^(-b.r) := by
        rw [abs_div,abs_of_pos hq',div_eq_mul_one_div]
        refine (mul_le_mul hv ((one_div_le_one_div_of_le hw.hp h.le).trans (w.inv b))
          (by positivity) (by positivity)).trans_eq ?_
        ring
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) hu 2).trans ?_
      rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
      have hs := Real.rpow_le_rpow_of_exponent_le hn
        (show -b.r * (↑(2 : ℕ) : ℝ) ≤ -b.r by push_cast; linarith [b.r_pos])
      rw [show (12*b.C)^2 = 144*b.C^2 by ring]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
  linarith [(abs_le.mp hh).2,show 0 ≤ b.C^2*(N : ℝ)^(-b.r) by positivity]

end FareyFourthMoment
