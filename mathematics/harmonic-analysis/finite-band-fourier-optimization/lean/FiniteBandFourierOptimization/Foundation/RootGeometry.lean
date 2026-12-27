-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.RootGeometry. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Phase
public import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# The contractive square root of the difference from one
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Causal

def root (z : ℂ) := Complex.sqrt (1-z)
def child (z : ℂ) := 1-root z
def weight (z : ℂ) := (1+root z)⁻¹
def factor (z : ℂ) := (root z)⁻¹

variable {z : ℂ}

theorem root_sq (z : ℂ) : root z ^ 2 = 1-z := by simp [root, Complex.sqrt]

theorem root_re (z : ℂ) : 0 ≤ (root z).re := by
  rw [root,Complex.sqrt,Complex.cpow_inv_two_re]
  positivity

theorem weight_bound (z : ℂ) : ‖weight z‖ ≤ 1 := by
  have he := Complex.re_le_norm (1+root z)
  rw [Complex.add_re,Complex.one_re] at he
  rw [weight,norm_inv]
  exact inv_le_one_of_one_le₀ (by linarith only [he,root_re z])

theorem root_nonzero (hz : ‖z‖ < 1) : root z ≠ 0 := by
  intro he
  have hh := root_sq z
  rw [he,zero_pow (by decide : 2 ≠ 0)] at hh
  rw [← sub_eq_zero.mp hh.symm,norm_one] at hz
  exact lt_irrefl _ hz

theorem weight_nonzero (z : ℂ) : 1+root z ≠ 0 := by
  intro he
  have hh := congrArg Complex.re he
  rw [Complex.add_re,Complex.one_re,Complex.zero_re] at hh
  linarith only [root_re z,hh]

theorem child_product (z : ℂ) : child z = z * weight z := by
  rw [weight,← div_eq_mul_inv,eq_div_iff (weight_nonzero z),child]
  linear_combination -(root_sq z)

theorem child_bound (z : ℂ) : ‖child z‖ ≤ ‖z‖ := by
  rw [child_product,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (weight_bound z)

theorem root_phase (hz : ‖z‖ < 1) : phase z = root z * conj (factor z) := by
  have hn := root_nonzero hz
  have he : ‖1-z‖ = ‖root z‖^2 := by rw [← root_sq,norm_pow]
  have hx : (‖1-z‖ : ℂ) = root z * conj (root z) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,he]
  have hu : z ≠ 1 := by rintro rfl;simp at hz
  rw [phase,ite_eq_right hu,hx,← root_sq,factor,map_inv₀]
  field_simp

theorem root_sector (hz : ‖z‖ < 1) :
    0 < ‖root z‖ ∧ ‖root z‖ ≤ 2 ∧ 12/17 ≤ (root z).re/‖root z‖ ∧
      (root z).re/‖root z‖ ≤ 1 := by
  have hr := norm_pos_iff.mpr (root_nonzero hz)
  have he : ‖root z‖^2 = ‖1-z‖ := by rw [← norm_pow,root_sq]
  have ha := norm_sub_le (1:ℂ) z
  rw [norm_one] at ha
  have hh := Complex.re_le_norm z
  have hu : (root z).re^2 = (‖1-z‖+(1-z).re)/2 := by
    rw [root,Complex.sqrt,Complex.cpow_inv_two_re,Real.sq_sqrt]
    rw [Complex.sub_re,Complex.one_re]
    linarith only [hh,hz,norm_nonneg (1-z)]
  rw [Complex.sub_re,Complex.one_re] at hu
  refine ⟨hr,by nlinarith only [hz,ha,he],(le_div_iff₀ hr).mpr ?_,
    (div_le_one hr).mpr (Complex.re_le_norm _)⟩
  nlinarith only [hr,root_re z,hh,hz,he,hu,sq_nonneg (‖root z‖-17/12*(root z).re)]

end Causal

end MathPapers.FiniteBandFourierOptimization
