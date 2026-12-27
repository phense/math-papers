-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.RootCredit. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.RootSector

/-!
# A square-root correction with an explicit reserve in the energy
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Causal

def refund (z : ℂ) := child z^2/2 + supplement z

variable {z : ℂ}

theorem centered (hz : ‖z‖ < 1) :
    Cubic.remainder z (phase z) + conj (refund z) = center z := by
  have hn := root_nonzero hz
  have hc : conj (root z) ≠ 0 := by simp [hn]
  have he : z = 1-root z^2 := by rw [root_sq,sub_sub_cancel]
  rw [Cubic.remainder,root_phase hz]
  unfold refund center supplement child factor
  conv_lhs => arg 1; arg 2; rw [he]
  simp only [map_add,map_sub,map_one,map_pow,map_mul,map_inv₀,map_div₀,map_ofNat]
  field_simp
  ring

theorem energy_root (z : ℂ) : energy z = ‖child z‖^2 - (child z^2).re := by
  have he : ‖1-z‖ = ‖root z‖^2 := by rw [← norm_pow,root_sq]
  have hx : child z ^ 2 = 1 - 2*root z + (1-z) := by
    unfold child;linear_combination root_sq z
  rw [energy,child_sq,he,hx]
  simp only [Complex.add_re,Complex.sub_re,Complex.one_re,two_mul]
  ring

theorem slope_remainder (z : ℂ) :
    slope z z = energy z + (Cubic.remainder z (phase z)).re := by
  have he := congrArg Complex.re (phase_norming z)
  simp only [slope,energy,Cubic.remainder,Complex.mul_re,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.div_ofNat_re,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re] at he ⊢
  linarith only [he]

theorem root_majorant (hz : ‖z‖ < 1) :
    ‖center z‖ + energy z/10 ≤ slope z z + 9/10*(child z^2).re + 3/2*(supplement z).re := by
  have he := congrArg Complex.re (centered hz)
  rw [Complex.add_re,Complex.conj_re,refund,Complex.add_re,Complex.div_ofNat_re,center,
    Complex.add_re,Complex.div_ofNat_re,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.re_ofReal_mul,Complex.conj_re] at he
  rw [slope_remainder,energy_root]
  linarith only [he,center_bound hz]

end Causal

end MathPapers.FiniteBandFourierOptimization
