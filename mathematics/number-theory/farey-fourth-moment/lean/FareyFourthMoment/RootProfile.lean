-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.RootHeight
import Mathlib.Tactic

/-!
# A second test of the transform recovers the square-root decay of the profile
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Set

open Prefix

theorem Prefix.Transform.near_zero {ε t : ℝ} {N : ℕ} (b : Transform ε) (w : Wide N t) :
    |F t| ≤ (4*(b.K+1)+(4+1/ε))*Real.sqrt t*(N:ℝ)^(-(1/2)+ε) := by
  have hn := w.frame.hn
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have ht := w.ge
  have ht0 := w.frame.hp
  have hx : t/N ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hp).mpr w.frame.le⟩
  have hh : |Rat.fareyDiscrepancy N (t/N)| ≤ |testSum (rot (t/N)) N| + 1 := by
    rw [rot_sum hn hx,abs_neg]
    have h := abs_sub (Rat.fareyDiscrepancy N (t/N)+1/2) (1/2:ℝ)
    rw [add_sub_cancel_right,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h
    linarith
  have hu := b.unit (Prefix.four w) (near_bound hn ht (by nlinarith [w.lo])) hh
  have hv := (profile_error hn ht0.le w.frame.le).trans (Prefix.log_cost b.pos w
    (right_mem_Icc.mpr ht0.le))
  have hs : Real.sqrt (2*(N:ℝ)/t) ≤ 4*Real.sqrt t := by
    have hh' : 2*(N:ℝ)/t ≤ 4^2*t := by rw [div_le_iff₀ ht0]; nlinarith [w.hi]
    exact (Real.sqrt_le_sqrt hh').trans_eq (by
      rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)])
  have hk := b.K_pos
  have he := b.pos
  have hd := hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ b.K+1)) (by positivity))
  have ha := hv.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr ht))
  rw [abs_sub_comm] at ha
  linarith only [hd,ha,abs_sub_abs_le_abs_sub (F t) (U N (t/N))]

/-- The forward height bound in Kaczorowski and Wiertelak's criterion for
the analytic remainder, derived here from a finite rotation. -/
theorem root_profile_of_rh (rh : RiemannHypothesis) {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → |F t| ≤ C*t^(-p) := by
  let ε := (1/2-p)/2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨b⟩ := transform_of_rh rh he
  have hk := b.K_pos
  refine ⟨4*(b.K+1)+(4+1/ε),by positivity,?_⟩
  intro t ht
  let n := ⌈4*t^2⌉₊
  have ht0 := zero_lt_one.trans_le ht
  have hl : 4*t^2 ≤ (n:ℝ) := Nat.le_ceil _
  have hu : (n:ℝ) < 4*t^2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have w : Wide n t := ⟨ht,hl,by nlinarith⟩
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < t^2)
    (by nlinarith : t^2 ≤ (n:ℝ)) (by unfold ε; linarith : -(1/2:ℝ)+ε ≤ 0)
  refine (b.near_zero w).trans ((mul_le_mul_of_nonneg_left hpow
    (by positivity)).trans_eq ?_)
  rw [mul_assoc,Real.sqrt_eq_rpow,← Real.rpow_natCast_mul ht0.le,← Real.rpow_add ht0,
    show (1/2:ℝ)+(2:ℕ)*(-(1/2:ℝ)+ε) = -p by unfold ε; push_cast; ring]

end FareyFourthMoment
