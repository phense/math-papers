-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.ModeBessel. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Duality.CompactModes

/-!
# A two-dimensional projection controls every translate
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Plane

open Response (slide slide_both slide_hat)

variable {f g h : ℝ → ℝ} {a b d t : ℝ}

def overlap (f h : ℝ → ℝ) (t : ℝ) := 2 * ∫ x, f x * slide (-t) h x

theorem Modes.bessel (w : Modes f g d) (hh : Both h) (a b : ℝ) :
    2*a*(∫ x, f x*h x) + 2*b*(∫ x, g x*h x) ≤ (∫ x, h x^2)+(a^2+b^2)/2 := by
  have ha := (w.first.l2.integrable_mul hh.l2).const_mul (2*a)
  have hb := (w.second.l2.integrable_mul hh.l2).const_mul (2*b)
  have hc := (w.first.l2.integrable_mul w.second.l2).const_mul (2*a*b)
  have hu := w.first.l2.integrable_sq.const_mul (a^2)
  have hv := w.second.l2.integrable_sq.const_mul (b^2)
  have hi := hh.l2.integrable_sq
  have he := integral_mono (ha.add hb) (((hi.add hu).add hv).add hc) (fun x ↦ by
    simp only [Pi.add_apply,Pi.mul_apply]
    linarith only [sq_nonneg (h x-a*f x-b*g x)])
  rw [integral_add' ha hb,integral_add' ((hi.add hu).add hv) hc,integral_add' (hi.add hu) hv,
    integral_add' hi hu] at he
  simp only [Pi.mul_apply,integral_const_mul,w.orthogonal,w.norm₁,w.norm₂,mul_zero] at he
  linarith only [he]

theorem Modes.contraction (w : Modes f g d) (t : ℝ) :
    overlap f f t ^ 2 + overlap g f t ^ 2 ≤ 1 := by
  have hh : (∫ x, slide (-t) f x ^ 2) = 1/2 :=
    (integral_sub_right_eq_self (fun x ↦ f x ^ 2) (-t)).trans w.norm₁
  have he := w.bessel (slide_both w.first (-t)) (overlap f f t) (overlap g f t)
  rw [hh] at he
  unfold overlap at *
  linarith only [he]

theorem overlap_zero (hf : ∀ x, x ∉ Ioo (0:ℝ) 1 → f x = 0)
    (hg : ∀ x, x ∉ Ioo (0:ℝ) 1 → g x = 0) (ht : 1 ≤ |t|) :
    overlap f g t = 0 := by
  have hh (x : ℝ) : f x * slide (-t) g x = 0 := by
    by_cases h : x ∈ Ioo (0:ℝ) 1
    · have he : x- -t ∉ Ioo (0:ℝ) 1 := fun k ↦ ht.not_gt
        (abs_lt.mpr ⟨by linarith [k.1,h.2],by linarith [k.2,h.1]⟩)
      rw [slide,hg _ he,mul_zero]
    rw [hf _ h,zero_mul]
  simp only [overlap,hh,integral_zero,mul_zero]

theorem overlap_frequency (hf : Both f) (hg : Both g) (t : ℝ) :
    (∫ y, wave t y * (hat f y * conj (hat g y))) = (π:ℂ) * (overlap f g t:ℂ) := by
  have he := hf.parseval (slide_both hg (-t))
  have hs (y : ℝ) : conj (hat (slide (-t) g) y) = wave t y * conj (hat g y) := by
    rw [slide_hat,map_mul,wave_conj]
    have hh : wave (-y) (-t) = wave t y := by unfold wave;push_cast;ring_nf
    rw [hh]
  simp_rw [hs,← mul_assoc,mul_comm (hat f _) (wave _ _),mul_assoc] at he
  rw [he,overlap]
  push_cast
  ring

end Plane

end MathPapers.FiniteBandFourierOptimization
