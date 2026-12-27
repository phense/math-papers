-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.RootSector. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.RootAngle

/-!
# Majorization after deleting the reflected convolution powers
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Causal

def center (z : ℂ) := child z^2/2 + child z * conj (child z) * conj (factor z)
def supplement (z : ℂ) := child z^2 * factor z

variable {z w : ℂ}

theorem norm_identity (q : ℂ) (hw : w ≠ 0) :
    (‖w‖ * ‖q^2/2 + q*conj q * conj (w⁻¹)‖)^2 =
      (‖q‖^2)^2 + ‖w‖^2 * ((‖q‖^2)^2/4 + ‖q‖^2 * (q^2*w⁻¹).re) := by
  have hh : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have he : q^2/2 * conj (q*conj q * conj (w⁻¹)) = (↑(‖q‖^2 : ℝ):ℂ) * (q^2*w⁻¹)/2 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,map_mul,starRingEnd_self_apply,
      Complex.conj_ofReal]
    ring
  rw [mul_pow,← Complex.normSq_eq_norm_sq (_+_),Complex.normSq_add,he,
    Complex.div_ofNat_re,Complex.re_ofReal_mul,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,norm_div,norm_pow,Complex.norm_ofNat,norm_mul,norm_mul,
    Complex.norm_conj,Complex.norm_conj,norm_inv]
  field_simp
  ring

theorem child_sq (z : ℂ) : ‖child z‖^2 = 1+‖root z‖^2-2*(root z).re := by
  rw [child,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_one,
    Complex.normSq_eq_norm_sq,one_mul,Complex.conj_re]

theorem supplement_re (hz : ‖z‖ < 1) :
    (supplement z).re = (root z).re + (root z).re / ‖root z‖^2 - 2 := by
  have hn := root_nonzero hz
  have he : supplement z = root z + (root z)⁻¹ - 2 := by
    unfold supplement child factor
    field_simp
    ring
  rw [he,Complex.sub_re,Complex.add_re,Complex.inv_re,Complex.normSq_eq_norm_sq]
  norm_num

theorem center_bound (hz : ‖z‖ < 1) :
    ‖center z‖ ≤ ‖child z‖^2 * (9/10 + (factor z).re) + (supplement z).re/2 := by
  obtain ⟨hr,hu,hc,hv⟩ := root_sector hz
  have he : (factor z).re = (root z).re/‖root z‖/‖root z‖ := by
    rw [factor,Complex.inv_re,Complex.normSq_eq_norm_sq,div_div, sq]
  rw [he]
  refine real_sector hr hu hc hv (sq_nonneg _) ?_ ?_ (norm_identity _ (root_nonzero hz))
  · rw [child_sq]
    field_simp
    nlinarith only [sq_nonneg (‖root z‖^2 - (root z).re)]
  rw [supplement_re hz,child_sq]
  field_simp
  ring

end Causal

end MathPapers.FiniteBandFourierOptimization
