module

public import OneSidedSmoothing.Auxiliary
public import OneSidedSmoothing.Equality

/-!
# The unrestricted half-line problem

The auxiliary function is selected by a convex minimum on the fixed unit
interval. The law below is defined by a survival function and a dilation.
Every minimizer agrees with this construction as a Borel measure.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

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

theorem Best.solution (h : Best p) (ha : 0 < a) (hn : LawAt ν a) :
    ((optimalValue p - log a : ℝ) : EReal) ≤ extendedJ ν ∧
    (extendedJ ν = ((optimalValue p - log a : ℝ) : EReal) ↔ ν = optimizer p a) := by
  have hm := h.1.smooth_window.first_pos
  have hh := h.1.optimizer_law ha
  have hv : extendedJ (optimizer p a) = ((optimalValue p - log a : ℝ) : EReal) := by
    simp [extendedJ, hh.2.1, hh.2.2]
  by_cases fn : FiniteCost ν
  · have hs := div_pos hm ha
    obtain ⟨hi,he⟩ := finiteCost_dilate_and_value hs fn
    have hu := hn.dilate hs
    rw [div_mul_cancel₀ _ ha.ne'] at hu
    have hJ : J (dilate (first (smooth p) / a) ν) =
        J ν - (optimalValue p - log a) + J (law (smooth p)) := by
      rw [he, log_div hm.ne' ha.ne', optimalValue]; ring
    have he' : extendedJ ν = (J ν : EReal) := by simp [extendedJ,fn]
    refine ⟨?_, ?_, fun hν ↦ hν.symm ▸ hv⟩
    · rw [he', EReal.coe_le_coe_iff]
      linarith [h.optimal hu hi]
    · rw [he', EReal.coe_eq_coe_iff]
      intro hν
      have heq := h.equality hu hi (by rw [hJ,hν,sub_self,zero_add])
      rw [optimizer, ← heq, ← inv_div, dilate_inverse hs]
  · have he' : extendedJ ν = ⊤ := by simp [extendedJ, fn]
    exact ⟨by rw [he']; exact le_top, fun hν ↦ False.elim
      (EReal.top_ne_coe _ (he'.symm.trans hν)), fun hν ↦ hν.symm ▸ hv⟩

theorem Best.minimum_eq (h : Best p) (ha : 0 < a) :
    minimum a = ((optimalValue p - log a : ℝ) : EReal) := by
  apply IsLeast.csInf_eq
  have hh := h.1.optimizer_law ha
  refine ⟨⟨optimizer p a,hh.1,?_⟩,?_⟩
  · exact (h.solution ha hh.1).2.mpr rfl
  · rintro _ ⟨ν,hν,rfl⟩
    exact (h.solution ha hν).1

end MathPapers.OneSidedSmoothing
