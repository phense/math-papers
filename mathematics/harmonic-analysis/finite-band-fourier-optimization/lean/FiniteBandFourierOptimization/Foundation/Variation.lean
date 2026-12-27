-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.Variation. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Survival

/-!
# A continuous representative for a difference of tails
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

variable {ν μ : Measure ℝ} {a b : ℝ} {u : ℝ → ℝ}

theorem char_sub (hn : LawAt ν a) (hm : LawAt μ b) (t : ℝ) :
    (t : ℂ)*Complex.I * hat (surv ν - surv μ) t = charFun ν t - charFun μ t := by
  rw [hat_sub hn.surv_integrable hm.surv_integrable, mul_sub, hn.char_surv, hm.char_surv]
  ring

theorem integrable_hat_sub (hn : LawAt ν a) (hm : LawAt μ b)
    (fn : FiniteCost ν) (fm : FiniteCost μ) :
    Integrable (hat (surv ν - surv μ)) := by
  have hc := continuous_hat (hn.surv_integrable.sub hm.surv_integrable)
  refine integrable_of_pos_norm hc.aestronglyMeasurable ?_ (fun t ↦ by simp [hat_neg])
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1), integrableOn_union]
  refine ⟨hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self, ?_⟩
  have hh := ((hn.finite_iff.mp fn).add (hm.finite_iff.mp fm))
  refine Integrable.mono' hh hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := zero_lt_one.trans ht
  have h := norm_sub_le (charFun ν t) (charFun μ t)
  rw [← char_sub hn hm, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht'] at h
  rw [Pi.add_apply, ← add_div, le_div_iff₀ ht', mul_comm]
  exact h

/-- All contact arguments below may use a continuous variation, even for
singular competitors. The value at the origin follows by inversion on the
*negative* half-line and continuity. -/
structure Variation (ν μ : Measure ℝ) (u : ℝ → ℝ) : Prop where
  rep : u =ᵐ[volume] surv ν - surv μ
  continuous : Continuous u
  left : ∀ x ≤ 0, u x = 0
  l1 : Integrable u
  fourier : Integrable (hat u)
  char : ∀ t : ℝ, (t : ℂ)*Complex.I * hat u t = charFun ν t - charFun μ t

theorem variation_exists (hn : LawAt ν a) (hm : LawAt μ b)
    (fn : FiniteCost ν) (fm : FiniteCost μ) : ∃ u, Variation ν μ u := by
  have := hn.1
  have := hm.1
  have hi := hn.surv_integrable.sub hm.surv_integrable
  have hf := integrable_hat_sub hn hm fn fm
  let v := back (hat (surv ν - surv μ))
  have hv : Continuous v := continuous_back hf
  have he : v =ᵐ[volume] surv ν - surv μ := by
    filter_upwards [ae_continuousAt_surv ν, ae_continuousAt_surv μ] with x hx hy
    exact back_hat hi hf (hx.sub hy)
  refine ⟨v, he, hv, ?_, hi.congr he.symm, by rw [hat_congr he]; exact hf, ?_⟩
  · have hh : EqOn v (fun _ ↦ 0) (Iio (0 : ℝ)) := by
      intro x hx
      have hx' : x < 0 := hx
      rw [show v x = (surv ν - surv μ) x from back_hat hi hf
          ((continuousAt_surv_neg ν hx').sub (continuousAt_surv_neg μ hx')),
        Pi.sub_apply, surv_nonpos _ hx'.le, surv_nonpos _ hx'.le, sub_zero]
    have hcl := hh.closure hv continuous_const
    rw [closure_Iio] at hcl
    exact fun x hx ↦ hcl hx
  · rw [hat_congr he]
    exact char_sub hn hm

theorem Variation.integral (h : Variation ν μ u) (hn : LawAt ν a) (hm : LawAt μ b) :
    (∫ x, u x) = a - b := by
  simp only [integral_congr_ae h.rep, Pi.sub_apply, integral_sub hn.surv_integrable hm.surv_integrable,
    hn.surv_integral, hm.surv_integral]

theorem Variation.inverse (h : Variation ν μ u) (x : ℝ) : back (hat u) x = u x :=
  back_hat h.l1 h.fourier h.continuous.continuousAt

theorem Variation.bound (h : Variation ν μ u) (x : ℝ) :
    |u x| ≤ (∫ t, ‖hat u t‖) / (2*π) := by
  simpa only [h.inverse] using back_bound (hat u) x

theorem Variation.ext [IsFiniteMeasure ν] [IsFiniteMeasure μ] (h : Variation ν μ u)
    (hu : u =ᵐ[volume] 0) : ν = μ := by
  apply Measure.ext_of_charFun
  funext t
  apply sub_eq_zero.mp
  rw [← h.char, hat_congr hu]
  simp [hat]

end MathPapers.FiniteBandFourierOptimization
