-- SPDX-License-Identifier: CC-BY-4.0
import FiniteBandFourierOptimization.Support

open MeasureTheory Set Real
open MathPapers.FiniteBandFourierOptimization
open MathPapers.FiniteBandFourierOptimization.Cutoff

#check exact_sizes
#check common_support
#check support_bounds
#check linear_size
#check concentration
#check shared_data

#print axioms exists_solution
#print axioms exact_sizes
#print axioms common_support
#print axioms support_bounds
#print axioms linear_size
#print axioms concentration
#print axioms shared_data

variable {a T : ℝ} {μ : Measure ℝ}

/-- The probability regime, including the boundary. -/
example (ha : 0 < a) (ht : 0 < T) (h : a*T ≤ 1) (hm : Solves μ a T) :
    2 ≤ μ.support.ncard ∧ (μ.support.ncard : ℝ) ≤ 697 ∧ 1/22 ≤ μ.real {0} := by
  obtain ⟨_,_,hl,_,hu⟩ := support_bounds hm ha ht
  have hb := hm.initial_bound ha ht
  rw [max_eq_left h] at hu hb
  exact ⟨hl, by linarith, by linarith⟩

/-- The linear regime, also including the boundary. -/
example (ha : 0 < a) (ht : 0 < T) (h : 1 ≤ a*T) (hm : Solves μ a T) :
    a*T/2048 ≤ (μ.support.ncard : ℝ) ∧ (μ.support.ncard : ℝ) ≤ 1+696*(a*T) ∧
    ∀ x, μ.real {x} ≤ 2048/(a*T) := by
  obtain ⟨_,_,_,hl,hu⟩ := support_bounds hm ha ht
  rw [max_eq_right h] at hl hu
  refine ⟨hl,hu,fun x ↦ ?_⟩
  simpa only [max_eq_right h] using (hm.concentration ha ht x).1
