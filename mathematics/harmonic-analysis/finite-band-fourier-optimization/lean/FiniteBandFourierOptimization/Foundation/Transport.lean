-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing (Stretch, SignedDifference). See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Square

/-!
# Dilation and translation in the angular Fourier convention
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

def stretch (r : ℝ) (p : ℝ → ℝ) (x : ℝ) := r⁻¹ * p (r⁻¹*x)

variable {r : ℝ} {p : ℝ → ℝ}

theorem stretch_mass (hr : 0 < r) (p : ℝ → ℝ) :
    (∫ x, stretch r p x) = ∫ x, p x := by
  unfold stretch
  rw [integral_const_mul, Measure.integral_comp_mul_left p r⁻¹, inv_inv,
    abs_of_pos hr, smul_eq_mul, inv_mul_cancel_left₀ hr.ne']

theorem hat_stretch (hr : 0 < r) (p : ℝ → ℝ) (t : ℝ) :
    hat (stretch r p) t = hat p (r*t) := by
  have he (x : ℝ) : wave t x * (stretch r p x : ℂ) =
      r⁻¹ • (wave (r*t) (r⁻¹*x) * (p (r⁻¹*x) : ℂ)) := by
    have hh : wave (r*t) (r⁻¹*x) = wave t x := by
      unfold wave
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, show r*t*(r⁻¹*x) = t*x by
        field_simp]
    rw [hh,stretch,Complex.ofReal_mul,Complex.real_smul]
    ring
  simp only [hat,he]
  rw [integral_smul, Measure.integral_comp_mul_left
    (fun x ↦ wave (r*t) x * (p x : ℂ)) r⁻¹, inv_inv, abs_of_pos hr,inv_smul_smul₀ hr.ne']

namespace Response

variable {v : ℝ → ℝ}

def slide (d : ℝ) (v : ℝ → ℝ) (x : ℝ) := v (x-d)

theorem slide_both (hv : Both v) (d : ℝ) : Both (slide d v) := by
  have hi : Integrable (slide d v) := hv.l1.comp_sub_right d
  exact ⟨hi,(memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
    (hv.l2.integrable_sq.comp_sub_right d)⟩

theorem slide_hat (d : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    hat (slide d v) t = wave t d * hat v t := by
  rw [hat,← integral_add_right_eq_self _ d,hat,← integral_const_mul]
  simp only [slide,add_sub_cancel_right,wave_add]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only;ring)

end Response

end MathPapers.FiniteBandFourierOptimization
