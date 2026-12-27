-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.MultiplierOrder. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.RootMultiplier
public import FiniteBandFourierOptimization.Foundation.RootCredit

/-!
# Quantitative positivity under multiplication by the square-root factors
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Causal

variable {F Z : ℝ → ℂ} {d : Prop} {a : ℝ}

/-- The constant term of a positive series gives a lower bound. -/
theorem Positive.gain (hf : Positive F d) (hz : Keeps Z)
    (ht : Keeps (fun t ↦ Z t - (a:ℂ))) (x : ℝ) :
    a * back F x ≤ back (fun t ↦ Z t * F t) x := by
  have he := (ht hf).nn x
  have h (t : ℝ) : (Z t-a) * F t = Z t * F t - a • F t := by
    rw [sub_mul,Complex.real_smul]
  simp only [h] at he
  rw [show (fun t ↦ Z t * F t - a • F t) =
       (fun t ↦ Z t * F t) - fun t ↦ a • F t from rfl,
    back_sub (G:=fun t ↦ a • F t) (hz hf).l1 (hf.l1.smul a),back_smul] at he
  exact sub_nonneg.mp he

theorem Positive.gain_reflected (hf : Positive F d) (hz : Keeps Z)
    (ht : Keeps (fun t ↦ Z t - (a:ℂ))) (x : ℝ) :
    a * back F x ≤ back (fun t ↦ conj (Z t) * F t) x := by
  have he := hf.reflect.gain hz ht (-x)
  have hh := back_conj (fun t ↦ Z t * conj (F t)) x
  simp only [map_mul,starRingEnd_self_apply] at hh
  rw [back_conj,neg_neg,← hh] at he
  exact he

/-- Abstract hypotheses on a symbol of bounded mass. In particular these
hold for transforms of one-sided, nonnegative L¹ ∩ L² functions. -/
structure Input (Z : ℝ → ℂ) (b : ℝ) : Prop where
  meas : Measurable Z
  bound : ∀ t, ‖Z t‖ ≤ b
  keeps : Keeps Z
  square : Positive (fun t ↦ Z t^2) True
  autocorr : Positive (fun t ↦ Z t*conj (Z t)) False

variable {b : ℝ}

theorem Input.norm_int (h : Input Z b) : Integrable (fun t ↦ ‖Z t‖^2) := by
  simpa only [norm_pow] using h.square.l1.norm

theorem Input.scaled (h : Input Z b) (ha : 0 ≤ a) : Input (fun t ↦ a • Z t) (a*b) := by
  refine ⟨by have := h.meas;fun_prop,fun t ↦ ?_,h.keeps.smul ha,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (h.bound t) ha
  · simpa only [Complex.real_smul,mul_pow,Complex.ofReal_pow] using!
      h.square.smul (sq_nonneg a)
  have he (z : ℂ) : a • z * conj (a • z) = a^2 • (z*conj z) := by
    rw [Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal,Complex.ofReal_pow]
    ring
  simp only [he]
  exact h.autocorr.smul (sq_nonneg a)

theorem Input.lt (h : Input Z b) (hb : b < 1) (t : ℝ) : ‖Z t‖ < 1 :=
  (h.bound t).trans_lt hb

theorem Input.child_square (h : Input Z b) (hb : b < 1) :
    Positive (fun t ↦ child (Z t)^2) True ∧
    ∀ x, back (fun t ↦ Z t^2) x / 4 ≤ back (fun t ↦ child (Z t)^2) x := by
  have hw := h.keeps.root_weight (h.lt hb)
  have ht : Keeps (fun t ↦ weight (Z t) - ((1/2:ℝ):ℂ)) := by
    push_cast;exact h.keeps.weight_tail (h.lt hb)
  have he (z : ℂ) : child z ^ 2 = weight z * (weight z * z^2) := by
    rw [child_product];ring
  simp only [he]
  refine ⟨hw (hw h.square),fun x ↦ ?_⟩
  linarith only [h.square.gain hw ht x,(hw h.square).gain hw ht x]

theorem Input.child_norm (h : Input Z b) (hb : b < 1) :
    Positive (fun t ↦ child (Z t)*conj (child (Z t))) False ∧
    ∀ x, back (fun t ↦ Z t * conj (Z t)) x / 4 ≤
      back (fun t ↦ child (Z t)*conj (child (Z t))) x := by
  have hw := h.keeps.root_weight (h.lt hb)
  have ht : Keeps (fun t ↦ weight (Z t) - ((1/2:ℝ):ℂ)) := by
    push_cast;exact h.keeps.weight_tail (h.lt hb)
  have he (z : ℂ) : child z * conj (child z) =
      conj (weight z) * (weight z * (z*conj z)) := by
    rw [child_product,map_mul];ring
  simp only [he]
  refine ⟨hw.reflected (hw h.autocorr),fun x ↦ ?_⟩
  linarith only [h.autocorr.gain hw ht x,(hw h.autocorr).gain_reflected hw ht x]

end Causal

end MathPapers.FiniteBandFourierOptimization
