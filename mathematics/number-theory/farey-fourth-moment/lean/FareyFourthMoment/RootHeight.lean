-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.PrefixRotations
import Mathlib.Tactic

/-!
# Pointwise comparison at both sides of a rational point
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment.Prefix
open Set

variable {ε S t x : ℝ} {a q N : ℕ}

theorem four (w : Wide N S) : 4 ≤ N := by
  have hn : (4:ℝ) ≤ N := by nlinarith [w.lo,w.ge]
  exact_mod_cast hn

theorem log_cost (he : 0 < ε) (w : Wide N S) (ht : t ∈ Icc (0:ℝ) S) :
    t/N*(1+Real.log (4*(N:ℝ))) ≤ (4+1/ε)*(N:ℝ)^(-(1/2)+ε) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast w.frame.hn
  have hp := zero_lt_one.trans_le hn
  have hw := (div_le_div_of_nonneg_right ht.2 hp.le).trans w.width
  have hh : 1+Real.log (4*(N:ℝ)) ≤ (4+1/ε)*(N:ℝ)^ε := by
    rw [Real.log_mul (by norm_num) hp.ne',add_mul,one_div,inv_mul_eq_div]
    linarith [Real.one_le_rpow hn he.le,Real.log_le_sub_one_of_pos
      (by norm_num : (0:ℝ) < 4),Real.log_le_rpow_div hp.le he]
  exact ((mul_le_mul_of_nonneg_left hh (div_nonneg ht.1 hp.le)).trans
    (mul_le_mul_of_nonneg_right hw (by positivity))).trans_eq
      (by rw [Real.rpow_add hp]; ring)

theorem signed_cost (he : 0 < ε) (w : Wide N S) (hq : 0 < q)
    (ht : t ∈ Icc (0:ℝ) S) :
    t/N * (1+Real.log N) + t/N * (1+Real.log (4*(N:ℝ)))/q + 1/N ≤
      (2*(4+1/ε)+1)*(N:ℝ)^(-(1/2)+ε) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast w.frame.hn
  have hp := zero_lt_one.trans_le hn
  have hd := log_cost he w ht
  have hd₁ := (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (1:ℝ)) (Real.log_le_log hp (by linarith : (N:ℝ) ≤ 4*N)))
    (div_nonneg ht.1 hp.le)).trans hd
  have ha := Real.log_nonneg (by linarith : 1 ≤ 4*(N:ℝ))
  have hd₂ := (div_le_self (mul_nonneg (div_nonneg ht.1 hp.le)
    (add_nonneg zero_le_one ha)) (by exact_mod_cast hq : (1:ℝ) ≤ q)).trans hd
  have hi : 1/(N:ℝ) ≤ (N:ℝ)^(-(1/2)+ε) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  linarith only [hd₁,hd₂,hi]

def Transform.height (b : Transform ε) := 2*(b.K+1) + (2*(4+1/ε)+1)

theorem Transform.height_pos (b : Transform ε) : 0 < b.height := by
  have := b.K_pos
  have := b.pos
  unfold height
  positivity

theorem displacement (hn : 1 ≤ N) (hq : 0 < q) (ha : Nat.Coprime a q)
    (haq : a ≤ q) (hx : x ∈ Icc (0:ℝ) 1) (ht : |(q:ℝ)*x-a| = t/N)
    (ht0 : 0 ≤ t) (htN : t ≤ N) :
    |(|U N x - U N ((a:ℝ)/q)|) - (|F t/q|)| ≤
      t/N * (1+Real.log N) + t/N * (1+Real.log (4*(N:ℝ)))/q + 1/N := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  by_cases hr : (a:ℝ) ≤ q*x ∧ a < q
  · have hh := rational_profile_right hn hq ha hr.2 ht0 htN
    rw [abs_of_nonneg (sub_nonneg.mpr hr.1)] at ht
    rw [show ((a:ℝ)+t/N)/q = x by rw [← ht]; field_simp; ring] at hh
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (hh.trans (le_add_of_nonneg_right
      (by positivity)))
  · have hu : (q:ℝ)*x ≤ a := by
      by_cases hl : a < q
      · exact le_of_not_ge (fun h ↦ hr ⟨h,hl⟩)
      · rw [show a = q by omega]
        exact mul_le_of_le_one_right hp.le hx.2
    have ha0 : 0 < a := by
      by_contra! h
      have he : a = 0 := by omega
      apply hr
      rw [he,Nat.cast_zero]
      exact ⟨mul_nonneg hp.le hx.1,hq⟩
    have hh := rational_profile_left hn hq ha ha0 haq ht0 htN
    rw [abs_of_nonpos (sub_nonpos.mpr hu)] at ht
    rw [show ((a:ℝ)-t/N)/q = x by rw [← ht]; field_simp; ring,← sub_neg_eq_add] at hh
    simpa only [abs_neg] using (abs_abs_sub_abs_le_abs_sub _ _).trans hh

/-- This comparison is valid even for a point of discontinuity and a denominator
larger than the order. The denominator only enters through its square root. -/
theorem Transform.fit (b : Transform ε) (w : Wide N S) (hq : 0 < q)
    (ha : Nat.Coprime a q) (haq : a ≤ q) (hx : x ∈ Icc (0:ℝ) 1)
    (ht : |(q:ℝ)*x-a| = t/N) (ht' : t ∈ Icc (0:ℝ) S) :
    |(|U N x|) - (|F t/q|)| ≤ b.height*Real.sqrt q*(N:ℝ)^(-(1/2)+ε) := by
  have hc := b.center (four w) hq ha haq
  have hd := (displacement w.frame.hn hq ha haq hx ht ht'.1
    (ht'.2.trans w.frame.le)).trans (signed_cost b.pos w hq ht')
  have hh : |(|U N x|) - (|U N x - U N ((a:ℝ)/q)|)| ≤ |U N ((a:ℝ)/q)| := by
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [sub_sub_cancel])
  have hg := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ q by exact_mod_cast hq)
  have he := b.pos
  refine (abs_sub_le _ |U N x - U N ((a:ℝ)/q)| _).trans
    ((add_le_add (hh.trans hc) (hd.trans (le_mul_of_one_le_right
      (by positivity) hg))).trans_eq ?_)
  unfold height
  ring

end FareyFourthMoment.Prefix
