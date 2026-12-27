-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.PrefixContour
import Mathlib.Tactic

/-!
# The height and the exponents in the bounded partial sum estimate
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment.Prefix
open MeasureTheory Set

variable {σ c T y δ x C B W : ℝ}

theorem right_edge (hy : 4 ≤ y) (hc : c = 1+1/Real.log y) :
    1 < c ∧ c ≤ 2 ∧ y^c ≤ 3*y := by
  have hp : 0 < y := by linarith
  have hl : 1 < Real.log y := by
    have hexp : Real.exp 1 < y := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp
  have hl' : 0 < Real.log y := by linarith
  rw [hc]
  refine ⟨by linarith [div_pos zero_lt_one hl'],
    by linarith [(div_le_one hl').mpr hl.le],?_⟩
  rw [Real.rpow_add hp,Real.rpow_one,Real.rpow_def_of_pos hp,mul_one_div_cancel hl'.ne']
  nlinarith [Real.exp_one_lt_d9]

theorem Box.reciprocal_uniform (w : Box σ c T) (hc : 0 ≤ C)
    (hd : 0 < δ) (hd' : δ ≤ 1)
    (h : ∀ z : ℂ, σ ≤ z.re → z.re ≤ 2 → ‖reciprocal z‖ ≤ C*(1+|z.im|)^δ) :
    ∀ z ∈ rect σ c T, ‖reciprocal z‖ ≤ 2*C*T^δ := by
  intro z hz
  obtain ⟨hu,hv⟩ := w.mem.mp hz
  have ht := w.pos
  have hh : 1+|z.im| ≤ 2*T := by linarith [abs_le.mpr hv,w.high]
  have h2 : (2:ℝ)^δ ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two hd').trans_eq (Real.rpow_one 2)
  calc
    _ ≤ C*(1+|z.im|)^δ := h z hu.1 (hu.2.trans w.upper)
    _ ≤ C*(2*T)^δ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hh hd.le) hc
    _ ≤ C*(2*T^δ) := by
      rw [Real.mul_rpow zero_le_two ht.le]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) hc
    _ = _ := by ring

theorem truncation_le (hxy : x ≤ y) (hy : 1 ≤ y) (hc : 0 ≤ C) :
    x*(C*y*Real.log y/y^3) ≤ C := by
  have hp := zero_lt_one.trans_le hy
  have hl := Real.log_nonneg hy
  have hu : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos hp]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ ≤ y*(C*y*y) := by gcongr
    _ = _ := by ring

theorem horizontal_le (hxy : x ≤ y) (hy : 1 ≤ y)
    (hyc : y^c ≤ 3*y) (hc : 0 ≤ C) :
    4*(x*C*y^c/y^3) ≤ 12*C := by
  have hp := zero_lt_one.trans_le hy
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ ≤ 4*(y*C*(3*y)) := by gcongr
    _ = 12*C*y^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (by decide)) (by positivity)

theorem powers_le (hy : 1 ≤ y) (hs : 0 ≤ σ) (hd : 0 < δ) (hb : 1 ≤ B)
    (hc : 0 ≤ C) {P : ℝ} (hp : 0 ≤ P) :
    3*(2*C*(y^3)^δ)*y^σ*(W*Real.sqrt B*(y^3)^δ) + 12*(2*C*(y^3)^δ) + P ≤
      (6*C*W+24*C+P)*Real.sqrt B*y^(σ+6*δ) := by
  have hy' := zero_lt_one.trans_le hy
  have hb' := Real.one_le_sqrt.mpr hb
  have ht : (y^3)^δ ≤ Real.sqrt B*y^(σ+6*δ) := by
    rw [← Real.rpow_natCast_mul hy'.le]
    exact (Real.rpow_le_rpow_of_exponent_le hy (by push_cast; linarith)).trans
      (le_mul_of_one_le_left (by positivity) hb')
  have h1 : 1 ≤ Real.sqrt B*y^(σ+6*δ) := one_le_mul_of_one_le_of_one_le hb'
    (Real.one_le_rpow hy (by positivity))
  have he : y^σ*(y^3)^δ*(y^3)^δ = y^(σ+6*δ) := by
    rw [← Real.rpow_natCast_mul hy'.le,← Real.rpow_add hy',← Real.rpow_add hy']
    congr 1
    push_cast
    ring
  calc
    _ = 6*C*W*Real.sqrt B*y^(σ+6*δ) + 24*C*(y^3)^δ + P := by rw [← he]; ring
    _ ≤ 6*C*W*Real.sqrt B*y^(σ+6*δ) + 24*C*(Real.sqrt B*y^(σ+6*δ)) +
        P*(Real.sqrt B*y^(σ+6*δ)) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by positivity)))
        (le_mul_of_one_le_right hp h1)
    _ = _ := by ring

end FareyFourthMoment.Prefix
