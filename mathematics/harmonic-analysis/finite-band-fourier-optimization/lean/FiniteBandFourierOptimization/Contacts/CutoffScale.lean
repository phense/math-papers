-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.CutoffScale. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Attainment
public import Mathlib.Analysis.Complex.ExponentialBounds
public import FiniteBandFourierOptimization.Duality.Loss

/-!
# Dilation and strict decrease of the finite-band value
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {ν μ : Measure ℝ} {a b T s : ℝ}

theorem scale_difference (hn : LawAt ν a) (hm : LawAt μ b) (hs : 0 < s) (T : ℝ) :
    shortCost (dilate s ν) (T/s) - shortCost (dilate s μ) (T/s) =
      shortCost ν T - shortCost μ T := by
  have he : cut (dilate s ν) (T/s) - cut (dilate s μ) (T/s) =
      fun t ↦ s * ((cut ν T - cut μ T) (s*t)) := by
    funext t
    have hh : t ≤ T/s ↔ s*t ≤ T := le_div_iff₀' hs
    simp only [Pi.sub_apply,cut,indicator,mem_Iic,hh,kernel,dilate,charFun_map_mul]
    by_cases h : s*t ≤ T
    · simp only [ite_eq_left h,← sub_div,sub_sub_sub_cancel_right]
      rw [div_mul_eq_div_div,mul_div_assoc',mul_div_cancel₀ _ hs.ne']
    simp only [ite_eq_right h,sub_self,mul_zero]
  rw [← (cut_int (hn.dilate hs) _).2,← (cut_int (hm.dilate hs) _).2,
    ← integral_sub' (cut_int (hn.dilate hs) _).1 (cut_int (hm.dilate hs) _).1,
    he,integral_const_mul,integral_comp_mul_left_Ioi _ _ hs,mul_zero,
    smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul,
    integral_sub' (cut_int hn _).1 (cut_int hm _).1,(cut_int hn _).2,(cut_int hm _).2]

theorem Solves.scale (hn : Solves ν a T) (hs : 0 < s) :
    Solves (dilate s ν) (s*a) (T/s) := by
  refine ⟨hn.law.dilate hs,?_⟩
  intro μ hm
  have h := hm.dilate (inv_pos.mpr hs)
  rw [inv_mul_cancel_left₀ hs.ne'] at h
  have he := scale_difference hn.law h hs T
  have hl := dilate_inverse (inv_pos.mpr hs) μ
  rw [inv_inv] at hl
  rw [← sub_nonpos,← hl,he]
  exact sub_nonpos.mpr (hn.least h)

theorem exists_solution (ha : 0 < a) (T : ℝ) :
    ∃ ν : Measure ℝ, Solves ν a T := by
  obtain ⟨ν,hν⟩ := unit_exists (T*a)
  have he := hν.scale ha
  rw [mul_one,mul_div_cancel_right₀ _ ha.ne'] at he
  exact ⟨_,he⟩

theorem drop (hn : LawAt ν 1) (ht : 0 < T) :
    ∃ μ : Measure ℝ, LawAt μ (3*(T+2*π)/T) ∧ shortCost μ T + 1 ≤ shortCost ν T := by
  obtain ⟨p,hp⟩ := exists_best
  let b := 3*(T+2*π)/T
  have hb : 0 < b := by unfold b;positivity
  obtain ⟨hm,ff,he⟩ := hp.1.optimizer_law hb
  refine ⟨_,hm,?_⟩
  have hh := scale_difference hn hm ht T
  rw [div_self ht.ne'] at hh
  have hu := short_lower (hn.dilate ht) (mul_nonneg ht.le zero_le_one) le_rfl
  have hv := short_upper (finiteCost_dilate_and_value ht ff).1 le_rfl
  rw [(finiteCost_dilate_and_value ht ff).2,he] at hv
  rw [mul_one,div_one,hp.value_eq] at hu
  have hx : 3*(T+2*π) = T*b := by unfold b; field_simp
  have hy := congrArg log hx
  rw [log_mul (by norm_num) (by positivity),log_mul ht.ne' hb.ne'] at hy
  have hz : 1 ≤ log 3 := (le_log_iff_exp_le (by norm_num)).mpr exp_one_lt_three.le
  linarith only [hh,hu,hv,hy,hz]

end Cutoff

end MathPapers.FiniteBandFourierOptimization
