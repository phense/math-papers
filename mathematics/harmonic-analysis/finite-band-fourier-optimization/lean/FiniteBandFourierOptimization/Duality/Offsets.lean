-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.PhaseOffset. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Duality.Loss

/-!
# Comparison with the constant phase at infinity
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Plane

variable {p : ℝ → ℝ} {ν : Measure ℝ} {r b t T L : ℝ}

theorem phase_offset (p : ℝ → ℝ) (r t : ℝ) :
    ‖phaseTest p (r*t) - (-Complex.I)‖ ≤ 2*‖hat p (r*t)‖ := by
  rw [phaseTest,← mul_sub_one,norm_mul,norm_neg,Complex.norm_I,one_mul,
    norm_sub_rev,← map_one (starRingEnd ℂ),← map_sub,RCLike.norm_conj]
  exact phase_bound _

theorem cutoff_offset (hp : Window p) (hb : 0 < b) (hT : 0 < T) (ht : 0 < t) :
    ‖compactPhase p b T t - phaseTest p (b/first (smooth p)*t)‖ ≤ 2*π*(t/T) := by
  let r := b/first (smooth p)
  have hr : 0 < r := div_pos hb hp.smooth_window.first_pos
  have hf := (standard_kernel (mul_pos hr hT)).chord (r*t)
  rw [abs_of_pos (mul_pos hr ht),standard_first (mul_pos hr hT)] at hf
  unfold compactPhase rescale phased
  rw [← mul_sub_one,norm_mul,phaseTest_norm,one_mul]
  refine hf.trans_eq ?_
  field_simp

def profileEnergy (p : ℝ → ℝ) (t : ℝ) := ‖hat p (1/first (smooth p)*t)‖^2

theorem energy_budget (hp : Best p) (T : ℝ) :
    IntegrableOn (profileEnergy p) (Ioc 0 T) ∧
    (∫ t in Ioc 0 T, profileEnergy p t) ≤ 32 := by
  let r := 1/first (smooth p)
  have hm := hp.1.smooth_window.first_pos
  have hr : 1 ≤ r := (one_le_div hm).mpr hp.1.smooth_window.first_le
  have hr' := one_pos.trans_le hr
  have hi : Integrable (fun t ↦ ‖hat p (r*t)‖^2) :=
    (integrable_comp_mul_left_iff _ hr'.ne').mpr hp.1.hat_two.norm.integrable_sq
  refine ⟨hi.integrableOn, (setIntegral_le_integral hi (ae_of_all _ fun _ ↦ sq_nonneg _)).trans ?_⟩
  rw [Measure.integral_comp_mul_left (fun t ↦ ‖hat p t‖^2) r, abs_of_pos (inv_pos.mpr hr'),
    smul_eq_mul, hp.1.plancherel]
  exact (mul_le_of_le_one_left (mul_nonneg (by positivity) (squareMass_nonneg p))
    (inv_le_one_of_one_le₀ hr)).trans (by
      linarith only [mul_le_mul_of_nonneg_left hp.norm_bound pi_pos.le,pi_lt_four])

end Plane

end MathPapers.FiniteBandFourierOptimization
