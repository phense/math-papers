module

public import OneSidedSmoothing.IntegerBoundary

/-!
# A tent test for the derivative on an open unit interval
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Entire

open Regularity Response

variable {x : ℝ} {p : ℝ → ℝ}

theorem continuous_green (hx : x ∈ Ioc (0:ℝ) 1) : Continuous (green x) := by
  have he : green x = fun t ↦ x*max (1-max t 0) 0-max (x-max t 0) 0 := by
    funext t
    rcases le_or_gt t 0 with ht|ht
    · rw [green_off hx _ (fun h ↦ ht.not_gt h.1),max_eq_right ht,sub_zero,sub_zero,
        max_eq_left zero_le_one,max_eq_left hx.1.le,mul_one,sub_self]
    rw [max_eq_left ht.le,green_value hx.1 ht]
  rw [he]
  fun_prop

theorem integrable_green (hx : 0 < x) : Integrable (hat (green x)) := by
  have hh := green_both hx
  have hi := (hh.hat_two.norm.integrable_sq.add (green_jet hx)).add integrable_inv_one_add_sq
  refine hi.mono' (continuous_hat hh.l1).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  change ‖hat (green x) t‖ ≤ ‖hat (green x) t‖^2+t^2*‖hat (green x) t‖^2+(1+t^2)⁻¹
  have hk : 0 < 1+t^2 := by positivity
  apply (mul_le_mul_iff_right₀ hk).mp
  rw [mul_add,mul_inv_cancel₀ hk.ne']
  nlinarith only [sq_nonneg ((1+t^2)*‖hat (green x) t‖-1),norm_nonneg (hat (green x) t),
    mul_nonneg (sq_nonneg t) (norm_nonneg (hat (green x) t))]

theorem Boundary.tent {A : Spectrum} (ha : Boundary A) (hx : x ∈ Ioc (0:ℝ) 1) :
    Integrable (fun t ↦ (A t * conj (hat (green x) t)).re) ∧
      (∫ t, (A t * conj (hat (green x) t)).re) = 0 := by
  refine ha.pair (green_both hx.1).l1 (integrable_green hx.1) (continuous_green hx)
    fun k ↦ green_off hx k fun h ↦ ?_
  have h₀ : (0:ℤ) < k := by exact_mod_cast h.1
  have h₁ : k < (1:ℤ) := by exact_mod_cast h.2
  omega

structure Cell (f : ℝ → ℝ) : Prop extends Both f where
  off : ∀ x, x ∉ Ioo (0:ℝ) 1 → f x = 0

def tangentBox (x : ℝ) := amplify x (stretch x flat-flat)

theorem tangentBox_value (hx : 0 < x) (t : ℝ) :
    tangentBox x t = (Ioo (0:ℝ) x).indicator (fun _ ↦ (1:ℝ)) t - x*flat t := by
  rw [tangentBox,amplify,Pi.sub_apply,mul_sub,stretch,mul_inv_cancel_left₀ hx.ne',sub_left_inj]
  have h : x⁻¹*t ∈ Ioo (0:ℝ) 1 ↔ t ∈ Ioo (0:ℝ) x := by
    simp [inv_mul_eq_div,lt_div_iff₀ hx,div_lt_iff₀ hx]
  simp [flat,Set.indicator,h]

theorem tangentBox_cell (hx : x ∈ Ioc (0:ℝ) 1) : Cell (tangentBox x) := by
  have hb := (flat_window.toBoth.stretch hx.1).sub flat_window.toBoth
  refine ⟨⟨hb.l1.const_mul _,hb.l2.const_mul _⟩,fun t ht ↦ ?_⟩
  rw [tangentBox_value hx.1,flat_window.off _ ht,
    indicator_of_notMem (fun hh : t ∈ Ioo (0:ℝ) x ↦ ht ⟨hh.1,hh.2.trans_le hx.2⟩),mul_zero,sub_zero]

theorem tangentBox_zero (hx : 0 < x) : (∫ t, tangentBox x t) = 0 := by
  unfold tangentBox amplify
  rw [integral_const_mul,integral_sub' (flat_window.toBoth.stretch hx).l1 flat_window.l1,
    stretch_mass hx,sub_self,mul_zero]

theorem tangentBox_transform (hx : 0 < x) (t : ℝ) :
    jet (hat (green x)) t = hat (tangentBox x) t := by
  rw [jet,mul_neg,neg_mul,green_transform hx,tangentBox,amplify_hat,
    hat_sub (flat_window.toBoth.stretch hx).l1 flat_window.l1,hat_stretch hx]
  ring

theorem tangentBox_test (hp : Cell p) (hx : 0 < x) :
    (∫ t, p t * tangentBox x t) = (∫ t in (0:ℝ)..x, p t)-x*(∫ t, p t) := by
  have he (t : ℝ) : p t * tangentBox x t = (Ioo (0:ℝ) x).indicator p t - x*p t := by
    rw [tangentBox_value hx,mul_sub]
    congr 1
    · simp [Set.indicator]
    by_cases h : t ∈ Ioo (0:ℝ) 1
    · simp [flat,h,mul_comm]
    simp [hp.off _ h]
  simp_rw [he]
  rw [integral_sub (hp.l1.indicator measurableSet_Ioo) (hp.l1.const_mul _),
    integral_indicator measurableSet_Ioo,integral_const_mul,intervalIntegral.integral_of_le hx.le,
    integral_Ioc_eq_integral_Ioo]

end Entire

end MathPapers.OneSidedSmoothing
