-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.RootSquares
import Mathlib.Tactic

/-!
# Extending the square estimate across the complement and the excluded centers
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment.Prefix
open Set

variable {ε S x : ℝ} {N : ℕ}

def Transform.globalCost (b : Transform ε) (v : Fast) := b.squares v + 128*v.C^2

theorem Transform.globalCost_pos (b : Transform ε) (v : Fast) : 0 < b.globalCost v :=
  add_pos_of_pos_of_nonneg (b.squares_pos v) (by positivity)

theorem Transform.outside (b : Transform ε) (v : Fast) (w : Wide N S)
    (hx : x ∈ restAt N S) :
    U N x ^ 2 ≤ b.globalCost v * (N:ℝ)^(-(1/2)+2*ε) := by
  obtain ⟨a,q,hq,ha,hcop,hqs,he⟩ := dirichlet_window w.ge w.frame.le hx.1
  have hn : (1:ℝ) ≤ N := by exact_mod_cast w.frame.hn
  have hp := zero_lt_one.trans_le hn
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  let t := |(q:ℝ)*x-a| * (N:ℝ)
  have ht : |(q:ℝ)*x-a| = t/N := (mul_div_cancel_right₀ _ hp.ne').symm
  have hh : t ∈ Icc (0:ℝ) S := ⟨by unfold t; positivity,((lt_div_iff₀ hp).mp he).le⟩
  have hd := b.square v w hq hcop ha hx.1 ht hh (hqs.trans w.denominator)
  have hv := v.pos
  have hc := b.pos
  have hsmall : (F t/q)^2 ≤ 128*v.C^2*(N:ℝ)^(-(1/2)+2*ε) := by
    rcases le_or_gt (q:ℝ) S with h|h
    · have h₀ := (w.frame.rest_away hx a q hq ha hcop h).resolve_right (not_le.mpr he)
      have ht0 : t = 0 := by simp [t,h₀]
      simp only [ht0,profile_initial zero_lt_one,mul_zero,zero_div,zero_pow (by decide : 2 ≠ 0)]
      positivity
    · have hNq : (N:ℝ) ≤ 8*(q:ℝ)^2 := by nlinarith [w.hi,w.ge]
      calc
        _ ≤ (4*v.C)^2/(q:ℝ)^2 := by
          rw [div_pow,← sq_abs (F t)]
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) (v.profile_bound hh.1) _) (by positivity)
        _ ≤ 128*v.C^2 * (N:ℝ)^(-(1:ℝ)) := by
          rw [Real.rpow_neg_one,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) hp]
          exact (mul_le_mul_of_nonneg_left hNq (sq_nonneg _)).trans_eq (by ring)
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn
          (by linarith)) (by positivity)
  rw [globalCost,add_mul]
  linarith only [(abs_le.mp hd).2,hsmall]

theorem Transform.excess (b : Transform ε) (v : Fast) (w : Wide N S)
    (hx : x ∈ Icc (0:ℝ) 1) :
    |U N x ^ 4 - spread N S x| + (U N x ^ 4 - spread N S x) ≤
      4*b.globalCost v*(N:ℝ)^(-(1/2)+2*ε)*U N x ^ 2 := by
  have hg := b.globalCost_pos v
  rw [mul_assoc (4:ℝ)]
  by_cases h : x ∈ arcsAt N S
  · obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp h
    have ht := w.frame.cell_iff hi |>.mp he
    have hh := b.window v w hi (Ioo_subset_Icc_self ht)
    rw [w.frame.point_coord hi] at hh
    rw [w.spread_cell hi he]
    exact excess_fourth (by positivity) ((abs_le.mp hh).2.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)))
  · rw [spread_off h,show (0:ℝ) = 0^4 by norm_num]
    apply excess_fourth (by positivity)
    simpa using b.outside v w (show x ∈ restAt N S from ⟨hx,h⟩)

end FareyFourthMoment.Prefix
