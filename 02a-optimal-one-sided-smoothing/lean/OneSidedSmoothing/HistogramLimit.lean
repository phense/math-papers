module

public import OneSidedSmoothing.RoundScale

/-!
# The infimum over decreasing histograms with a rational mean budget
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram

def family (N : ℕ) (a : ℝ) (c : ℕ → ℝ) : Prop :=
  Weights N c ∧ 0 < mean N c ∧ second N c ≤ 2*mean N c*(a+1/(12*a))

def value (N : ℕ) (a : ℝ) (c : ℕ → ℝ) : ℝ :=
  J (mixUniform (grid N c) (mean N c)) + log a

variable {N : ℕ} {a : ℝ} {c : ℕ → ℝ}

theorem family_upper (ha : 0 < a) (hN : 6*a ≤ N) :
    ∃ c : ℕ → ℝ, family N a c ∧ value N a c ≤ seriesValue := by
  obtain ⟨c,hc,hm,hs,hj⟩ := finite_comparison ha hN
  refine ⟨c,⟨hc,hm.symm ▸ (by positivity : 0 < π*a/2),?_⟩,?_⟩
  · rw [hm]
    apply hs.trans
    field_simp
    nlinarith [pi_gt_three]
  · unfold value
    linarith

end Histogram

end MathPapers.OneSidedSmoothing
