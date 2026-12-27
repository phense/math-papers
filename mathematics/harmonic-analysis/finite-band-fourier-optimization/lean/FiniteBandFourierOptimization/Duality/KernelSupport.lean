-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.KernelSupport. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Duality.SignedKernel

/-!
# One-sided domination by the translated kernel and the resulting supporting inequality
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Plane

open Response (slide slide_hat)

variable {f p : ℝ → ℝ} {a x T : ℝ}

theorem SignedKernel.left (h : SignedKernel f T) (hx : x ≤ a) : 1 ≤ tail (slide a f) x := by
  have ha := h.toUnitMass.translate a
  have hh := integral_add_compl (s:=Iic x) measurableSet_Iic ha.l1
  rw [ha.mass,compl_Iic,integral_Iic_eq_integral_Iio] at hh
  have hl : (∫ y in Iio x, slide a f y) ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Iio fun y hy ↦ ?_
    have ht := sub_neg.mpr ((mem_Iio.mp hy).trans_le hx)
    exact nonpos_of_mul_nonneg_right (h.sign _) ht
  unfold tail
  linarith

theorem SignedKernel.right (h : SignedKernel f T) (hx : a ≤ x) : 0 ≤ tail (slide a f) x := by
  refine setIntegral_nonneg measurableSet_Ioi fun y hy ↦ ?_
  have ht := sub_pos.mpr (hx.trans_lt (mem_Ioi.mp hy))
  exact nonneg_of_mul_nonneg_right (h.sign _) ht

theorem SignedKernel.upper (h : SignedKernel f T) (a : ℝ) :
    IntegrableOn (fun t ↦ ‖hat (slide a f) t‖/t) (Ioi 1) := by
  have hi : IntegrableOn (fun _ : ℝ ↦ (1:ℝ)) (Ioc 1 T) :=
    integrableOn_const (by rw [Real.volume_Ioc];finiteness)
  have hc := continuous_hat (h.toUnitMass.translate a).l1
  refine (hi.integrable_indicator measurableSet_Ioc).integrableOn.mono'
    (hc.norm.measurable.div measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(1:ℝ)))] with t ht
  have h1 := mem_Ioi.mp ht
  have ht0 : 0 < t := zero_lt_one.trans h1
  rw [slide_hat,norm_mul,wave_norm,one_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rcases le_total t T with hl|hl
  · rw [indicator_of_mem (show t ∈ Ioc 1 T from ⟨h1,hl⟩)]
    exact (div_le_one ht0).mpr ((h.norm _).trans h1.le)
  rw [h.support t (hl.trans (le_abs_self _)),norm_zero,zero_div]
  exact indicator_nonneg (fun _ _ ↦ zero_le_one) _

theorem SignedKernel.feasible (h : SignedKernel f T) (ha : 0 ≤ a) : Competitor (slide a f) :=
  ⟨h.toUnitMass.translate _,h.upper _,fun _ hx ↦ h.left (hx.trans ha),
    fun y _ ↦ (le_total a y).elim h.right (fun hy ↦ zero_le_one.trans (h.left hy))⟩

end Plane

end MathPapers.FiniteBandFourierOptimization
