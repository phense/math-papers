-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.ClosedBall. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.RadialPassage

/-!
# Two-sided bounds on the closed ball, with no moment or nonvanishing hypothesis
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Causal

variable {Z : ℝ → ℂ}

theorem scaled_square (a : ℝ) (z : ℂ) : (a • z)^2 = a^2 • z^2 := by
  simp only [Complex.real_smul,mul_pow,Complex.ofReal_pow]

theorem scaled_norm (a : ℝ) (z : ℂ) :
    a • z * conj (a • z) = a^2 • (z*conj z) := by
  simp only [Complex.real_smul,map_mul,Complex.conj_ofReal,Complex.ofReal_pow]
  ring

theorem Input.closed_ball (h : Input Z 1) : Estimates Z := by
  have he (n : ℕ) := (h.shrink n).open_ball (radius_mem n).2
  have hh (c : ℝ) : Tendsto (fun n ↦ radius n ^ 2 * c) atTop (𝓝 c) := by
    simpa only [one_pow,one_mul] using (radius_limit.pow 2).mul_const c
  refine ⟨?_,le_of_tendsto_of_tendsto' (h.total_limit.const_mul 2) h.charge_limit
    (fun n ↦ (he n).low),le_of_tendsto_of_tendsto' h.charge_limit (h.total_limit.const_mul 3)
    (fun n ↦ (he n).high),fun x hx ↦ ?_,fun x ↦ ?_⟩
  · refine le_of_tendsto_of_tendsto' ((hh _).div_const 4) h.total_limit fun n ↦ ?_
    have ha := (he n).reserve
    simp only [norm_smul,Real.norm_of_nonneg (radius_mem n).1,mul_pow,integral_const_mul] at ha
    exact ha
  · refine le_of_tendsto_of_tendsto' (((hh _).div_const 8).add ((hh _).div_const 4))
      (h.back_limit x) fun n ↦ ?_
    have ha := (he n).lower x hx
    simp only [scaled_square,scaled_norm,back_smul] at ha
    exact ha
  exact le_of_tendsto_of_tendsto' (((h.back_limit x).const_mul (2*π)).add
    (h.total_limit.div_const 10)) h.charge_limit (fun n ↦ (he n).upper x)

end Causal

end MathPapers.FiniteBandFourierOptimization
