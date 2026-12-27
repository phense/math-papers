-- SPDX-License-Identifier: CC-BY-4.0
import FiniteBandFourierOptimization.Reconstruction

open MeasureTheory Set Real Filter
open MathPapers.FiniteBandFourierOptimization
open MathPapers.FiniteBandFourierOptimization.Cutoff
open MathPapers.FiniteBandFourierOptimization.Plane

#check finite_reconstruction
#check terminal_formula
#check selection_tail
#check tail_bounds
#check terminal_reconstruction
#check reconstruct_minimum

#print axioms family_exists
#print axioms relative_derivative
#print axioms terminal_lipschitz
#print axioms selection_lipschitz
#print axioms finite_reconstruction
#print axioms terminal_formula
#print axioms selection_tail
#print axioms tail_bounds
#print axioms terminal_reconstruction
#print axioms reconstruct_minimum
#print axioms terminal_limit

variable {η : ℝ → Measure ℝ}

/-- No restriction on the selection at nonpositive arguments. -/
example (h : ∀ t > 0, Solves (η t) 1 t) :
    (∫ t in Ioi 0, (‖charFun (η t) t‖ - if t ≤ 1 then 1 else 0)/t) = J₀.toReal :=
  (terminal_formula h).2

/-- The raw upper tail and the compensated upper tail agree from one on. -/
example (h : ∀ t > 0, Solves (η t) 1 t) {T : ℝ} (ht : 1 ≤ T) :
    (∫ t in Ioi T, kernel (η t) t) ≤ 2*π/T := by
  have he : EqOn (fun t ↦ kernel (η t) t) (fun t ↦ ‖charFun (η t) t‖/t) (Ioi T) :=
    fun t hx ↦ by simp [kernel,(ht.trans_lt (mem_Ioi.mp hx)).not_ge]
  rw [setIntegral_congr_fun measurableSet_Ioi he]
  exact ((terminal_reconstruction h).2.2.2 T (one_pos.trans_le ht)).2.2
