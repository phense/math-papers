-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.CompactModes. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Duality.SignedTest
public import FiniteBandFourierOptimization.Foundation.Transport

/-!
# A contractive frequency cutoff from a compactly supported function and its derivative
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Plane

open Response (slide slide_both slide_hat)

structure Modes (f g : ℝ → ℝ) (d : ℝ) : Prop where
  pos : 0 < d
  first : Both f
  second : Both g
  norm₁ : (∫ x, f x^2) = 1/2
  norm₂ : (∫ x, g x^2) = 1/2
  off₁ : ∀ x, x ∉ Ioo (0:ℝ) 1 → f x = 0
  off₂ : ∀ x, x ∉ Ioo (0:ℝ) 1 → g x = 0
  differential : ∀ t, (d:ℂ)*hat g t = -((t:ℂ)*Complex.I)*hat f t

def base (f : ℝ → ℝ) (t : ℝ) := ‖hat f t‖^2 / π
def oddPart (f : ℝ → ℝ) (d t : ℝ) := t/d * base f t
def mixer (f : ℝ → ℝ) (d : ℝ) := base f + oddPart f d

variable {f g h : ℝ → ℝ} {a b d t : ℝ}

theorem Modes.inner (w : Modes f g d) (t : ℝ) :
    hat g t * conj (hat f t) = -(Complex.I*π)*(oddPart f d t:ℂ) := by
  apply mul_left_cancel₀ (show (d:ℂ) ≠ 0 by exact_mod_cast w.pos.ne')
  rw [← mul_assoc,w.differential,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    oddPart,base]
  push_cast
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hd : (d:ℂ) ≠ 0 := by exact_mod_cast w.pos.ne'
  field_simp

theorem Modes.orthogonal (w : Modes f g d) : (∫ x, f x*g x) = 0 := by
  have he := w.second.parseval_real w.first
  simp only [w.inner,Complex.mul_re,Complex.neg_re,Complex.I_re,
    Complex.ofReal_im,zero_mul,mul_zero,sub_zero,neg_zero,integral_zero] at he
  simp_rw [mul_comm (g _) (f _)] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by positivity)

theorem Modes.first_integral (w : Modes f g d) : (∫ t, base f t) = 1 := by
  unfold base
  rw [integral_div,w.first.plancherel,w.norm₁]
  field_simp

theorem Modes.second_identity (w : Modes f g d) (t : ℝ) :
    t^2 * base f t = d^2 * base g t := by
  have hh := congrArg norm (w.differential t)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos w.pos,
    norm_neg,Complex.norm_I,mul_one] at hh
  have he := congrArg (· ^ 2) hh
  rw [mul_pow,mul_pow,sq_abs] at he
  rw [base,base,← mul_div_assoc,← mul_div_assoc,he]

theorem Modes.second_integrable (w : Modes f g d) :
    Integrable (fun t ↦ t^2 * base f t) := by
  simp only [w.second_identity]
  exact (w.second.hat_two.norm.integrable_sq.div_const π).const_mul _

theorem Modes.second_integral (w : Modes f g d) :
    (∫ t, t^2 * base f t) = d^2 := by
  simp only [w.second_identity]
  unfold base
  rw [integral_const_mul,integral_div,
    w.second.plancherel,w.norm₂]
  field_simp

theorem base_integrable (hf : Both f) : Integrable (base f) :=
  hf.hat_two.norm.integrable_sq.div_const _

theorem base_nonneg (f : ℝ → ℝ) (t : ℝ) : 0 ≤ base f t := by
  unfold base;positivity

end Plane

end MathPapers.FiniteBandFourierOptimization
