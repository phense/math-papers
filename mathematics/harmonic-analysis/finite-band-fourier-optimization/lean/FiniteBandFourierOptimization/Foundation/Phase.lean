-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.Phase. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Moments

/-!
# The supporting functional for the auxiliary convex problem
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

/-- Phase of the difference from 1. Its value at 1 is immaterial in integrals. -/
def phase (z : ℂ) : ℂ :=
  if z = 1 then 1 else (1-z) / (‖1-z‖ : ℂ)

@[fun_prop] theorem measurable_phase : Measurable phase := by
  unfold phase
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const (by fun_prop)

theorem continuousAt_phase {z : ℂ} (hz : z ≠ 1) : ContinuousAt phase z := by
  have hn : (‖1-z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.symm)
  refine (show ContinuousAt (fun w : ℂ ↦ (1-w) / (‖1-w‖ : ℂ)) z by fun_prop).congr ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  simp [phase, show w ≠ 1 from hw]

theorem phase_norm (z : ℂ) : ‖phase z‖ = 1 := by
  by_cases h : z = 1
  · simp [phase, h]
  · have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
    simp [phase, h, div_self hn]

theorem phase_mul (z : ℂ) : 1-z = (‖1-z‖ : ℂ) * phase z := by
  by_cases h : z = 1
  · simp [h]
  · have hn : (‖1-z‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
    rw [phase, ite_eq_right h, mul_div_cancel₀ _ hn]

theorem phase_re {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ (phase z).re := by
  by_cases h : z = 1
  · simp [phase, h]
  have hr := congrArg Complex.re (phase_mul z)
  rw [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul] at hr
  exact nonneg_of_mul_nonneg_right (hr ▸ sub_nonneg.mpr ((Complex.re_le_norm z).trans hz))
    (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h)))

theorem phase_conj (z : ℂ) : phase (conj z) = conj (phase z) := by
  by_cases h : z = 1
  · simp [h, phase]
  have hn : conj z ≠ 1 := fun he ↦ h (by simpa using congrArg (conj : ℂ → ℂ) he)
  have he : ‖1-conj z‖ = ‖1-z‖ := by
    simpa only [map_sub, map_one] using Complex.norm_conj (1-z)
  simp [phase, hn, h, he]

theorem phase_bound (z : ℂ) : ‖1-phase z‖ ≤ 2*‖z‖ := by
  have h : ‖1-z-phase z‖ = |‖1-z‖-1| := by
    calc
      _ = ‖((‖1-z‖ : ℂ)-1) * phase z‖ := by
        congr 1; rw [sub_mul, one_mul, ← phase_mul]
      _ = _ := by rw [norm_mul, phase_norm, mul_one, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have he : |‖1-z‖-1| ≤ ‖z‖ := by simpa using abs_norm_sub_norm_le (1-z) 1
  have hi := norm_add_le z (1-z-phase z)
  rw [show z+(1-z-phase z) = 1-phase z by ring, h] at hi
  linarith

theorem phase_norming (z : ℂ) : (1-z) * conj (phase z) = (‖1-z‖ : ℂ) := by
  calc
    _ = (‖1-z‖ : ℂ) * (phase z * conj (phase z)) := by rw [← mul_assoc, ← phase_mul]
    _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, phase_norm]; simp

/-- Scalar convex energy and a real subgradient pairing. -/
def energy (z : ℂ) : ℝ := ‖1-z‖ - (1-z).re
def slope (z v : ℂ) : ℝ := ((1-phase z) * conj v).re

theorem energy_nonneg (z : ℂ) : 0 ≤ energy z := sub_nonneg.mpr (Complex.re_le_norm _)

theorem energy_le (z : ℂ) : energy z ≤ ‖z‖^2 := by
  have hh : ‖1-z‖^2 = 1 + ‖z‖^2 - 2*z.re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_eq_norm_sq,
      one_mul, Complex.conj_re]
  unfold energy
  rw [Complex.sub_re, Complex.one_re]
  nlinarith [sq_nonneg (‖1-z‖-1)]

theorem slope_bound (z v : ℂ) : |slope z v| ≤ 2*‖z‖*‖v‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right (phase_bound z) (norm_nonneg v)

theorem slope_le (z w : ℂ) : slope z (w-z) ≤ energy w - energy z := by
  have hh := Complex.re_le_norm ((1-w)*conj (phase z))
  rw [norm_mul, Complex.norm_conj, phase_norm, mul_one] at hh
  have he := congrArg Complex.re (phase_norming z)
  simp only [slope, energy, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, Complex.one_re, Complex.one_im, Complex.ofReal_re] at *
  linarith

variable {p v : ℝ → ℝ}

theorem Both.energy_integrable (hp : Both p) : Integrable (fun t ↦ energy (hat p t)) := by
  have hc := continuous_hat hp.l1
  refine hp.hat_two.norm.integrable_sq.mono' (by unfold energy; fun_prop) (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (energy_nonneg _)]
  exact energy_le _

theorem Both.slope_integrable (hp : Both p) (hv : Both v) :
    Integrable (fun t ↦ slope (hat p t) (hat v t)) := by
  have hc := continuous_hat hp.l1
  have hd := continuous_hat hv.l1
  refine ((hp.hat_two.norm.integrable_mul hv.hat_two.norm).const_mul 2).mono'
    (by apply Measurable.aestronglyMeasurable; unfold slope; fun_prop) (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, Pi.mul_apply, ← mul_assoc]
  exact slope_bound _ _

end MathPapers.FiniteBandFourierOptimization
