module

public import OneSidedSmoothing.Infimum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Normalized change of density followed by a measurable map
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

def average (ν : Measure ℝ) (w : ℝ → ℝ) := ∫ x, w x ∂ν

def tilt (ν : Measure ℝ) (w T : ℝ → ℝ) :=
  (ν.withDensity (fun x ↦ ENNReal.ofReal ((average ν w)⁻¹ * w x))).map T

structure Weight (ν : Measure ℝ) (w : ℝ → ℝ) : Prop where
  nn : ∀ x, 0 ≤ w x
  pos : ∀ᵐ x ∂ν, 0 < w x
  int : Integrable w ν

variable {ν : Measure ℝ} {w T : ℝ → ℝ} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem Weight.avg [IsProbabilityMeasure ν] (h : Weight ν w) :
    0 < average ν w := by
  have hn := ae_of_all ν h.nn
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro he
  have hh := (integral_eq_zero_iff_of_nonneg_ae hn h.int).mp he.symm
  obtain ⟨x,hx,he'⟩ := (h.pos.and hh).exists
  exact hx.ne' he'

theorem Weight.normalized (h : Weight ν w) (x : ℝ) : 0 ≤ (average ν w)⁻¹ * w x :=
  mul_nonneg (inv_nonneg.mpr (integral_nonneg h.nn)) (h.nn _)

theorem Weight.prob [IsProbabilityMeasure ν] (h : Weight ν w) (hm : Measurable T) :
    IsProbabilityMeasure (tilt ν w T) := by
  constructor
  rw [tilt,Measure.map_apply hm MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (h.int.const_mul (average ν w)⁻¹)
      (ae_of_all _ h.normalized), integral_const_mul]
  change ENNReal.ofReal ((average ν w)⁻¹ * average ν w) = _
  rw [inv_mul_cancel₀ h.avg.ne',ENNReal.ofReal_one]

theorem tilt_ae (ν : Measure ℝ) (w : ℝ → ℝ) (hm : Measurable T)
    {P : ℝ → Prop} (hp : MeasurableSet {x | P x}) (h : ∀ᵐ x ∂ν, P (T x)) :
    ∀ᵐ x ∂tilt ν w T, P x := by
  rw [tilt,ae_map_iff hm.aemeasurable hp]
  exact (withDensity_absolutelyContinuous _ _).ae_le h

theorem Weight.integral (h : Weight ν w) (hm : Measurable T) {g : ℝ → E} (hg : Measurable g) :
    (∫ y, g y ∂tilt ν w T) = (average ν w)⁻¹ • ∫ x, w x • g (T x) ∂ν := by
  rw [tilt,integral_map hm.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀
      (h.int.const_mul (average ν w)⁻¹).aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_smul]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    simp only [ENNReal.toReal_ofReal (h.normalized x),mul_smul])

theorem Weight.integrable (h : Weight ν w) (hm : Measurable T) {g : ℝ → E} (hg : Measurable g)
    (hi : Integrable (fun x ↦ w x • g (T x)) ν) :
    Integrable g (tilt ν w T) := by
  rw [tilt,integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable,
    integrable_withDensity_iff_integrable_smul₀'
      (h.int.const_mul (average ν w)⁻¹).aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (hi.smul (average ν w)⁻¹).congr (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.smul_apply,Function.comp_apply, ENNReal.toReal_ofReal (h.normalized x),mul_smul]

end Prime

end MathPapers.OneSidedSmoothing
