-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch (ScreenAccount, ScreenAngles, ScreenLoss). See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Duality.CompactPrice
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Phase loss and the integral identity for a finite band
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Plane

variable {ν : Measure ℝ} {a s T L t : ℝ} {p : ℝ → ℝ} {q : ℝ → ℂ}

def modulate (q : ℝ → ℂ) (s t : ℝ) := wave t s * q t

theorem Screen.modulate (h : Screen q T L) (s : ℝ) : Screen (Plane.modulate q s) T (L+|s|) := by
  have hm := h.measurable
  refine ⟨by unfold Plane.modulate wave;fun_prop,?_,?_,?_⟩
  · intro t
    rw [Plane.modulate,norm_mul,wave_norm,one_mul]
    exact h.norm t
  · intro t ht
    rw [Plane.modulate,h.off t ht,mul_zero]
  intro t ht
  have he := dist_triangle (wave t s * q t) (wave t s) 1
  simp only [dist_eq_norm,← mul_sub_one,norm_mul,wave_norm,one_mul] at he
  have hh : ‖wave t s-1‖ ≤ t * |s| := by
    rw [wave,mul_comm _ Complex.I,← Complex.ofReal_mul]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos ht]
  rw [Plane.modulate,mul_add]
  exact he.trans (add_le_add (h.near _ ht) hh)

theorem modulate_bill (q : ℝ → ℂ) (s x : ℝ) : bill (modulate q s) x = bill q (x+s) := by
  simp only [bill,line,evaluation,modulate,wave_add]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only;ring_nf)

def loss (q : ℝ → ℂ) (ν : Measure ℝ) (t : ℝ) :=
  (‖charFun ν t‖-(q t*charFun ν t).re)/t

theorem Screen.loss_nonneg (h : Screen q T L) (ν : Measure ℝ) (ht : 0 < t) :
    0 ≤ loss q ν t := by
  refine div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans ?_)) ht.le
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h.norm t)

theorem Screen.band_account (h : Screen q T L) (hn : LawAt ν a) :
    IntegrableOn (loss q ν) (Ioc 0 T) ∧ (∫ t in Ioc 0 T, loss q ν t) =
      shortCost ν T - ∫ x, shortBill q T x ∂ν := by
  have := hn.1
  have hj := h.product hn
  have he : loss q ν = fun t ↦ kernel ν t - ∫ x, line q x t ∂ν := by
    funext t
    rw [mean_line q hn,kernel,evaluation,loss]
    ring
  rw [he]
  refine ⟨(finite_segment hn T).sub hj.integral_prod_right,?_⟩
  have hi : IntegrableOn (fun t ↦ ∫ x, line q x t ∂ν) (Ioc 0 T) := hj.integral_prod_right
  unfold shortBill
  dsimp only
  rw [integral_sub (finite_segment hn T) hi,
    integral_integral_swap hj,shortCost]

theorem Screen.account (h : Screen q T L) (hT : 1 ≤ T) (hn : LawAt ν a) :
    IntegrableOn (loss q ν) (Ioc 0 T) ∧ (∫ t in Ioc 0 T, loss q ν t) =
      shortCost ν T - ∫ x, bill q x ∂ν := by
  rw [show bill q = _ from funext (h.bill_on hT)]
  exact h.band_account hn

theorem square_distance (a : ℝ) (z : ℂ) :
    ‖z-(a:ℂ)‖^2 = ‖z‖^2 - a^2 + 2*a*(a-z.re) := by
  rw [Cubic.norm_sq,Cubic.norm_sq,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem power_tail (C : ℝ) (hT : 0 < T) :
    IntegrableOn (fun t ↦ C/t^2) (Ioi T) ∧ (∫ t in Ioi T, C/t^2) = C/T := by
  have he : EqOn (fun t : ℝ ↦ C*t^(-2:ℝ)) (fun t ↦ C/t^2) (Ioi T) := by
    intro t ht
    dsimp only
    rw [Real.rpow_neg (hT.trans (mem_Ioi.mp ht)).le,rpow_two,div_eq_mul_inv]
  refine ⟨(integrableOn_congr_fun he measurableSet_Ioi).mp
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hT).const_mul C),?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hT,show (-2:ℝ)+1 = -1 by norm_num,
    Real.rpow_neg hT.le,rpow_one]
  ring

end Plane

end MathPapers.FiniteBandFourierOptimization
