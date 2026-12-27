-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.Solution. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Auxiliary
public import FiniteBandFourierOptimization.Foundation.Dual

/-!
# Attainment and scaling of the full objective
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

/-- Infimum of the extended cost over all half-line probabilities of mean a. -/
def minimum (a : ℝ) : EReal := sInf (extendedJ '' {μ : Measure ℝ | LawAt μ a})

def J₀ : EReal := minimum 1

def optimizer (p : ℝ → ℝ) (a : ℝ) : Measure ℝ :=
  dilate (a / first (smooth p)) (law (smooth p))

def optimalValue (p : ℝ → ℝ) : ℝ :=
  J (law (smooth p)) + log (first (smooth p))

theorem dilate_inverse {s : ℝ} (hs : 0 < s) (μ : Measure ℝ) :
    dilate s⁻¹ (dilate s μ) = μ := by
  unfold dilate
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, hs.ne']

variable {p : ℝ → ℝ} {a : ℝ} {ν : Measure ℝ}

theorem Window.optimizer_law (hp : Window p) (ha : 0 < a) :
    LawAt (optimizer p a) a ∧ FiniteCost (optimizer p a) ∧
    J (optimizer p a) = optimalValue p - log a := by
  have hm := hp.smooth_window.first_pos
  have hs := div_pos ha hm
  obtain ⟨hi,he⟩ := finiteCost_dilate_and_value hs hp.smooth_window.finite
  have hh := hp.smooth_window.at_first.dilate hs
  rw [div_mul_cancel₀ _ hm.ne'] at hh
  refine ⟨hh,hi,?_⟩
  rw [optimizer, he, optimalValue, log_div ha.ne' hm.ne']
  ring

/-- The real value of the full minimum. The next two lemmas prove its finiteness. -/
def fullValue : ℝ := J₀.toReal

theorem Best.minimum_eq (h : Best p) (ha : 0 < a) :
    minimum a = ((optimalValue p - log a : ℝ) : EReal) := by
  apply IsLeast.csInf_eq
  obtain ⟨hl,hi,hv⟩ := h.1.optimizer_law ha
  refine ⟨⟨optimizer p a,hl,by simp [extendedJ, hi, hv]⟩,?_⟩
  rintro _ ⟨μ,hμ,rfl⟩
  by_cases hf : FiniteCost μ
  · have hm := h.1.smooth_window.first_pos
    have hs := div_pos hm ha
    obtain ⟨hj,he⟩ := finiteCost_dilate_and_value hs hf
    have hu := hμ.dilate hs
    rw [div_mul_cancel₀ _ ha.ne'] at hu
    have hb := h.optimal hu hj
    rw [he, log_div hm.ne' ha.ne'] at hb
    simp only [extendedJ, ite_eq_left hf, EReal.coe_le_coe_iff, optimalValue]
    linarith
  · simp [extendedJ, hf]

theorem Best.value_eq (h : Best p) : fullValue = optimalValue p := by
  simp [fullValue, J₀, h.minimum_eq one_pos]

theorem full_minimum : J₀ = (fullValue : EReal) := by
  obtain ⟨p,hp⟩ := exists_best
  simp [J₀, hp.minimum_eq one_pos, hp.value_eq]

end MathPapers.FiniteBandFourierOptimization
