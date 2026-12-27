-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.AverageGradient. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Contacts.BillDerivative

/-!
# The derivative of the contact function averaged over another optimum
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {ν μ : Measure ℝ} {a L T x : ℝ} {q : ℝ → ℂ}

theorem gradient_averages (hq : Screen q T L) (hm : LawAt μ a)
    (he : ∀ᵐ t ∂volume.restrict (Ioc 0 T), q t * charFun μ t = (‖charFun μ t‖:ℂ)) :
    Integrable (gradient q T) μ ∧ (∫ x, gradient q T x ∂μ) = 0 := by
  have := hm.1
  have hi : IsFiniteMeasure (volume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc];finiteness⟩
  have hq' := turned_measurable hq
  have hj : Integrable (Function.uncurry (component (turned q) 0))
      (μ.prod (volume.restrict (Ioc 0 T))) := by
    refine (integrable_const (1:ℝ)).mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · unfold Function.uncurry component wave;fun_prop
    simp only [Function.uncurry,component,Real.norm_eq_abs,pow_zero,mul_one]
    exact (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul,wave_norm,mul_one];exact turned_bound hq _)
  refine ⟨hj.integral_prod_left,?_⟩
  unfold gradient integralMode
  rw [integral_integral_swap hj]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [he] with t ht
  have hu : Integrable (wave t) μ :=
    (integrable_const (1:ℝ)).mono' (by unfold wave;fun_prop) (ae_of_all _ fun x ↦ by simp)
  have hc : (∫ x, (turned q t * wave t x).re ∂μ) = (turned q t * charFun μ t).re := by
    rw [charFun_apply_real,← integral_const_mul]
    exact integral_re (hu.const_mul _)
  simp only [component,pow_zero,mul_one,hc,Pi.zero_apply]
  rw [turned,mul_right_comm (q t) Complex.I,ht,Complex.mul_I_re,Complex.ofReal_im,neg_zero]

theorem Priced.slack_derivative (hn : Priced ν T L) (x : ℝ) :
    HasDerivAt (slack ν T L) (gradient (polar ν T) T x + L) x := by
  have h := field_derivative (polar_screen hn.law hn.positive le_rfl) x
  simpa only [mul_one] using!
    (h.add (((hasDerivAt_id' x).sub_const 1).const_mul L)).sub_const (shortCost ν T)

theorem Priced.stationary (hn : Priced ν T L) (hx : 0 < x)
    (he : slack ν T L x = 0) : gradient (polar ν T) T x + L = 0 := by
  have h : IsLocalMin (slack ν T L) x := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [he]
    exact sub_nonneg.mpr (hn.minorant (mem_Ioi.mp hy).le)
  exact h.hasDerivAt_eq_zero (hn.slack_derivative x)

theorem Priced.average_gradient (hn : Priced ν T L) (hm : Solves μ 1 T) :
    Integrable (gradient (polar ν T) T) μ ∧ (∫ x, gradient (polar ν T) T x ∂μ) = 0 :=
  gradient_averages (polar_screen hn.law hn.positive le_rfl) hm.law
    (((hn.optimal_iff hm.law).mp hm).2)

end Cutoff

end MathPapers.FiniteBandFourierOptimization
