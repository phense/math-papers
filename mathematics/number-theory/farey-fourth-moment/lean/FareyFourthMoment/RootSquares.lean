-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.RootProfile
public import FareyFourthMoment.Excess
import Mathlib.Tactic

/-!
# An estimate for the squared discrepancy throughout the interval
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment.Prefix
open Set

variable {ε S t x : ℝ} {a q N : ℕ}

def Transform.squares (b : Transform ε) (v : Fast) :=
  3*b.height^2 + 8*v.C*b.height

theorem Transform.squares_pos (b : Transform ε) (v : Fast) : 0 < b.squares v := by
  have hh := b.height_pos
  have hv := v.pos
  unfold squares
  positivity

theorem Transform.square (b : Transform ε) (v : Fast) (w : Wide N S) (hq : 0 < q)
    (ha : Nat.Coprime a q) (haq : a ≤ q) (hx : x ∈ Icc (0:ℝ) 1)
    (ht : |(q:ℝ)*x-a| = t/N) (ht' : t ∈ Icc (0:ℝ) S)
    (hq' : (q:ℝ) ≤ 3*(N:ℝ)^(1/2:ℝ)) :
    |U N x ^ 2 - (F t/q)^2| ≤ b.squares v * (N:ℝ)^(-(1/2)+2*ε) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast w.frame.hn
  have hp := zero_lt_one.trans_le hn
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 := zero_lt_one.trans_le hq1
  have hv := v.pos
  have hb := b.height_pos
  have he := b.pos
  let e := |U N x| - |F t/q|
  have hh : |e| ≤ b.height*Real.sqrt q*(N:ℝ)^(-(1/2)+ε) :=
    b.fit w hq ha haq hx ht ht'
  have he2 : |e|^2 ≤ 3*b.height^2*(N:ℝ)^(-(1/2)+2*ε) := by
    refine (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans ?_
    rw [mul_pow,mul_pow,Real.sq_sqrt hq0.le,← Real.rpow_mul_natCast hp.le]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq'
      (sq_nonneg b.height)) (by positivity)).trans_eq ?_
    rw [mul_assoc, mul_assoc (3:ℝ), ← Real.rpow_add hp,
      show (1/2:ℝ) + (-(1/2)+ε)*(2:ℕ) = -(1/2)+2*ε by push_cast; ring]
    ring
  have heq : |e| / q ≤ b.height*(N:ℝ)^(-(1/2)+2*ε) := by
    have hs : Real.sqrt q ≤ (q:ℝ) := by
      nlinarith [Real.sq_sqrt hq0.le,Real.one_le_sqrt.mpr hq1]
    rw [div_le_iff₀ hq0]
    refine hh.trans ?_
    rw [mul_right_comm _ _ (q:ℝ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs hb.le)
      (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by positivity) (by positivity)
  have hec : |2*e*(|F t/q|)| ≤ 8*v.C*b.height*(N:ℝ)^(-(1/2)+2*ε) := by
    rw [abs_mul,abs_abs,abs_mul,abs_div,Nat.abs_cast,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [show 2*|e| * (|F t|/q) = |e|/q*(2*|F t|) by ring]
    exact (mul_le_mul heq (mul_le_mul_of_nonneg_left (v.profile_bound ht'.1)
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity) (by positivity)).trans_eq (by ring)
  have hid : U N x ^ 2 - (F t/q)^2 = e^2 + 2*e * |F t/q| := by
    rw [← sq_abs,← sq_abs (F t/q)]
    unfold e
    ring
  rw [hid,squares,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ hec)
  rw [abs_pow]
  exact he2

theorem Transform.window (b : Transform ε) (v : Fast) (w : Wide N S)
    {i : Index} (hi : i ∈ windowsAt S) (ht : t ∈ Icc (0:ℝ) S) :
    |U N (point N i t)^2 - (F t / i.1)^2| ≤ b.squares v * (N:ℝ)^(-(1/2)+2*ε) := by
  obtain ⟨hq,hqs,ha,_⟩ := w.frame.mem_windows.mp hi
  have hn : num i ≤ i.1 := by unfold num; split <;> omega
  exact b.square v w hq (w.frame.num_coprime hi) hn (w.frame.point_unit hi ht)
    (w.shift hi ht) ht (by linarith [w.sqrt.1,w.ge])

end FareyFourthMoment.Prefix
