-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch (BilateralCost, SignedMinimum). See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Duality.SignedCompetitor

/-!
# A supporting phase for signed densities
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Plane

variable {p u : ℝ → ℝ} {t : ℝ}

def phaseTest (p : ℝ → ℝ) (t : ℝ) := -Complex.I * conj (phase (hat p t))

def updated (p u : ℝ → ℝ) (t : ℝ) :=
  charFun (law (smooth p)) t + (t:ℂ)*Complex.I*hat u t

theorem phaseTest_norm (p : ℝ → ℝ) (t : ℝ) : ‖phaseTest p t‖ = 1 := by
  simp [phaseTest,phase_norm]

theorem update_identity (hp : Window p) (u : ℝ → ℝ) (ht : 0 < t) :
    phaseTest p t * updated p u t =
      (‖charFun (law (smooth p)) t‖ : ℂ) + (t:ℂ) * (conj (phase (hat p t)) * hat u t) := by
  rw [updated,phaseTest,mul_add,hp.norming ht]
  linear_combination -(t:ℂ)*conj (phase (hat p t))*hat u t * Complex.I_sq

variable {p f : ℝ → ℝ} {t : ℝ}

def evaluation (q : ℝ → ℂ) (t : ℝ) := ((q t).re - if t ≤ 1 then 1 else 0) / t

def pricing (p f : ℝ → ℝ) := evaluation (fun t ↦ phaseTest p t * hat f t)

theorem Competitor.update (h : Competitor f) (hp : Window p) (t : ℝ) :
    updated p (tail (f-smooth p)) t = hat f t := by
  have hh := h.difference (window_competitor hp.smooth_window).toUnitMass
  rw [updated,hh.frequency,hat_sub h.l1 hp.smooth_window.l1,hp.smooth_window.char,
    add_sub_cancel]

theorem Competitor.pricing_identity (h : Competitor f) (hp : Window p) (ht : 0 < t) :
    pricing p f t = kernel (law (smooth p)) t + linearTerm p (tail (f-smooth p)) t := by
  rw [pricing,evaluation,← h.update hp,update_identity hp _ ht,Complex.add_re,Complex.ofReal_re,
    Complex.re_ofReal_mul,kernel,linearTerm]
  field_simp
  ring

theorem Competitor.supporting (h : Competitor f) (hp : Best p) :
    IntegrableOn (pricing p f) (Ioi 0) ∧
    J (law (smooth p)) - π*level p*(first f-first (smooth p)) ≤ ∫ t in Ioi 0, pricing p f t := by
  have hs := hp.1.smooth_window
  have hc := h.change hs
  have hf := (hp.1.linear_integrable hc.both hc.fourier).integrableOn (s := Ioi 0)
  have he : pricing p f =ᵐ[volume.restrict (Ioi 0)]
      kernel (law (smooth p)) + linearTerm p (tail (f-smooth p)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using h.pricing_identity hp.1 ht
  refine ⟨(hs.finite.add hf).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add' hs.finite hf,← h.area (window_competitor hs).toUnitMass,J]
  linarith only [hc.lower hp]

end Plane

end MathPapers.FiniteBandFourierOptimization
