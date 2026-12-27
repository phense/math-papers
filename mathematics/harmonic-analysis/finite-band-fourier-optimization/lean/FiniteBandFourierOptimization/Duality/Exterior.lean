-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch (BilateralMargin, BilateralContact). See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Dual

/-!
# The polar inequality for variations with nonnegative exterior tails
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Plane

variable {p u : ℝ → ℝ} {a x : ℝ}

theorem global_margin (hp : Window p) (x : ℝ) :
    rest p x + (∫ y, p y^2) / 140 ≤ level p := by
  linarith only [hp.ray_margin x,hp.square_ge_one]

theorem exterior_margin (hp : Window p) (hx : x ∉ Ioo (0:ℝ) 1) :
    potential p x + 1/140 ≤ level p := by
  rw [potential,hp.off x hx,zero_div,zero_add]
  linarith only [global_margin hp x,hp.square_ge_one]

theorem reflection_nonneg (hp : Window p) (hu : Both u) (hl : ∀ x ≤ 0, 0 ≤ u x) :
    0 ≤ ∫ t, (hat p t * hat u t).re := by
  have hi : Integrable (fun t ↦ hat p t * hat u t) := hp.hat_two.integrable_mul hu.hat_two
  rw [show (∫ t, (hat p t * hat u t).re) = (∫ t, hat p t * hat u t).re from integral_re hi]
  have hh := hp.hat_convolution hu 0
  simp only [wave_zero,one_mul] at hh
  rw [hh,← Complex.ofReal_mul,Complex.ofReal_re]
  refine mul_nonneg (by positivity) (integral_nonneg (fun y ↦ ?_))
  by_cases hy : y ∈ Ioo (0:ℝ) 1
  · exact mul_nonneg (hp.nn _) (hl _ (sub_nonpos.mpr hy.1.le))
  simp [hp.off y hy]

/-- Variations in the Fourier algebra. Only the two exterior signs are imposed. -/
structure Change (u : ℝ → ℝ) : Prop where
  l1 : Integrable u
  continuous : Continuous u
  fourier : Integrable (hat u)
  outside : ∀ x, x ∉ Ioo (0:ℝ) 1 → 0 ≤ u x

variable {p u : ℝ → ℝ}

def excess (u : ℝ → ℝ) := (Ioo (0:ℝ) 1)ᶜ.indicator u

theorem Change.both (h : Change u) : Both u := by
  refine ⟨h.l1,(memLp_two_iff_integrable_sq h.l1.aestronglyMeasurable).mpr ?_⟩
  simp only [sq]
  exact h.l1.mul_bdd h.l1.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs]
    have hh := back_bound (hat u) x
    rw [back_hat h.l1 h.fourier h.continuous.continuousAt] at hh
    exact hh)

theorem Change.excess_integrable (h : Change u) : Integrable (excess u) :=
  h.l1.indicator measurableSet_Ioo.compl

theorem Change.excess_nonneg (h : Change u) (x : ℝ) : 0 ≤ excess u x :=
  indicator_nonneg h.outside x

theorem Change.left (h : Change u) (x : ℝ) (hx : x ≤ 0) : 0 ≤ u x :=
  h.outside x (fun hr ↦ hx.not_gt hr.1)

theorem Change.contact (h : Change u) (hp : Best p) :
    (∫ x, potential p x * u x) ≤ level p*(∫ x, u x) - (∫ x, excess u x)/140 := by
  have hi := hp.1.potential_integrable h.both
  have hj : Integrable (fun x ↦ level p*u x) := h.l1.const_mul _
  have hk := h.excess_integrable.div_const 140
  rw [← integral_const_mul,← integral_div,← integral_sub hj hk]
  apply integral_mono_ae hi (hj.sub hk)
  filter_upwards [hp.contact] with x hx
  rw [Pi.sub_apply]
  by_cases hh : x ∈ Ioo (0:ℝ) 1
  · rw [hx hh,excess,indicator_of_notMem (notMem_compl_iff.mpr hh),zero_div,sub_zero]
  · rw [excess,indicator_of_mem (mem_compl hh)]
    linarith only [mul_le_mul_of_nonneg_right (exterior_margin hp.1 hh) (h.outside _ hh)]

theorem Change.polar (h : Change u) (hp : Best p) :
    π*u 0 + π/140 * (∫ x, excess u x) - π*level p*(∫ x, u x) ≤
      ∫ t in Ioi 0, linearTerm p u t := by
  rw [hp.1.linear_whole h.both h.fourier h.continuous.continuousAt]
  linarith only [mul_le_mul_of_nonneg_left (h.contact hp) pi_pos.le,
    reflection_nonneg hp.1 h.both h.left]

theorem Change.lower (h : Change u) (hp : Best p) :
    -(π*level p)*(∫ x, u x) ≤ ∫ t in Ioi 0, linearTerm p u t := by
  linarith only [h.polar hp,mul_nonneg pi_pos.le (h.left 0 le_rfl),
    mul_nonneg pi_pos.le (integral_nonneg (μ := volume) h.excess_nonneg)]

end Plane

end MathPapers.FiniteBandFourierOptimization
