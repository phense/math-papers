-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.ModeKernel. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Duality.ModeBessel

/-!
# Signed contractive kernels of prescribed bandwidth and first moment
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Plane

open Response (slide slide_both slide_hat)

variable {f g : ℝ → ℝ} {a b d t : ℝ}

theorem Modes.weighted (w : Modes f g d) : Integrable (fun y ↦ y*base f y) := by
  have hc := continuous_hat w.first.l1
  refine ((base_integrable w.first).add w.second_integrable).mono' (by unfold base;fun_prop)
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (base_nonneg _ _),Pi.add_apply,← one_add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_abs y,sq_nonneg (|y|-1)]) (base_nonneg _ _)

theorem weighted_zero (f : ℝ → ℝ) : (∫ y, y*base f y) = 0 := by
  have hh := integral_neg_eq_self (fun y ↦ y*base f y) volume
  simp only [base,hat_neg,Complex.norm_conj,neg_mul,integral_neg] at hh
  unfold base
  linarith only [hh]

theorem Modes.odd_integrable (w : Modes f g d) : Integrable (oddPart f d) := by
  unfold oddPart
  simpa only [div_mul_eq_mul_div] using w.weighted.div_const d

theorem Modes.unit (w : Modes f g d) : UnitMass (mixer f d) := by
  refine ⟨(base_integrable w.first).add w.odd_integrable,?_,?_⟩
  · have hh (t : ℝ) : t*mixer f d t = t*base f t + t^2*base f t/d := by
      rw [mixer,Pi.add_apply,oddPart];ring
    simp only [hh]
    exact w.weighted.add (w.second_integrable.div_const _)
  · rw [mixer,integral_add' (base_integrable w.first) w.odd_integrable,w.first_integral]
    simp only [oddPart,div_mul_eq_mul_div,integral_div,weighted_zero,zero_div,add_zero]

theorem Modes.moment (w : Modes f g d) : MathPapers.FiniteBandFourierOptimization.first (mixer f d) = d := by
  have hh (t : ℝ) : t*mixer f d t = t*base f t + t^2*base f t/d := by
    rw [mixer,Pi.add_apply,oddPart];ring
  simp only [MathPapers.FiniteBandFourierOptimization.first,hh,integral_add w.weighted (w.second_integrable.div_const d),weighted_zero,
    integral_div,w.second_integral,zero_add]
  field_simp [w.pos.ne']

theorem base_frequency (hf : Both f) (t : ℝ) :
    hat (base f) t = (overlap f f t:ℂ) := by
  have hh := overlap_frequency hf hf t
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq] at hh
  rw [hat]
  simp only [base,Complex.ofReal_div,← mul_div_assoc,integral_div]
  rw [hh,mul_div_cancel_left₀ _ (show (π:ℂ) ≠ 0 by exact_mod_cast pi_ne_zero)]

theorem Modes.odd_frequency (w : Modes f g d) (t : ℝ) :
    hat (oddPart f d) t = Complex.I * (overlap g f t:ℂ) := by
  have hh := overlap_frequency w.second w.first t
  simp_rw [w.inner,mul_left_comm (wave _ _) (-(Complex.I*π)) _,integral_const_mul] at hh
  apply mul_left_cancel₀ (show -(Complex.I*π) ≠ 0 by
    exact neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast pi_ne_zero)))
  rw [hat,hh]
  linear_combination π * (overlap g f t:ℂ) * Complex.I_sq

theorem Modes.frequency (w : Modes f g d) (t : ℝ) :
    hat (mixer f d) t = (overlap f f t:ℂ)+Complex.I*(overlap g f t:ℂ) := by
  rw [← base_frequency w.first,← w.odd_frequency]
  simp only [mixer,hat,Pi.add_apply,Complex.ofReal_add,mul_add]
  exact integral_add (integrable_wave_mul (base_integrable w.first).ofReal _)
    (integrable_wave_mul w.odd_integrable.ofReal _)

theorem Modes.contractive (w : Modes f g d) (t : ℝ) : ‖hat (mixer f d) t‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [w.frequency,Cubic.norm_sq]
  simpa only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,one_mul,mul_zero,zero_mul,zero_sub,
    neg_zero,add_zero,zero_add,sub_zero,one_pow] using w.contraction t

theorem Modes.cutoff (w : Modes f g d) (ht : 1 ≤ |t|) : hat (mixer f d) t = 0 := by
  rw [w.frequency,overlap_zero w.off₁ w.off₁ ht,overlap_zero w.off₂ w.off₁ ht]
  simp

end Plane

end MathPapers.FiniteBandFourierOptimization
