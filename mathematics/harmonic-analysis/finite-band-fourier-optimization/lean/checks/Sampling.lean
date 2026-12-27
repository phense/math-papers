-- SPDX-License-Identifier: CC-BY-4.0
import FiniteBandFourierOptimization.Geometric

open MeasureTheory Set Real
open MathPapers.FiniteBandFourierOptimization
open MathPapers.FiniteBandFourierOptimization.Cutoff
open MathPapers.FiniteBandFourierOptimization.Plane

variable {a : ℝ} {μ : Measure ℝ} {n : ℕ} {r : ℕ → ℝ}

/-- Only the reading at the first positive node matters for the one-point sum. -/
example (r : ℕ → ℝ) : rightSum (node 1) r 1 = r 1 - 1 := by
  simp [rightSum,node_end one_pos,show node 1 0 = 0 by simp [node]]

example (hm : Solves μ a (1/a)) (hr : r 1 = ‖charFun μ (1/a)‖) :
    GeometricData r 1 a := by
  intro k hk hu
  obtain rfl : k = 1 := by omega
  rw [node_end one_pos,Nat.cast_one]
  exact ⟨μ,hm,hr⟩

/-- Zero certified gaps recover the exact error bound with the same measurements. -/
example (ha : 0 < a) (hn : 0 < n) (data : GeometricData r n a) :
    |log (n/a) + rightSum (node n) r n - (fullValue-log a)| ≤ geometricError n := by
  have hh (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ n) := data k hk hu
  have he := approximate_geometric (e:=fun _ ↦ 0) (r:=r) ha hn fun k hk hu ↦ by
    obtain ⟨ν,hν,hr⟩ := hh k hk hu
    exact ⟨ν,hν.law,hr,fun hμ ↦ by simpa using hν.least hμ⟩
  simpa using he

/-- There are feasible data for each positive mean and sample count. -/
example (ha : 0 < a) (n : ℕ) : ∃ r, GeometricData r n a := by
  choose ν hν using fun k : ℕ ↦ exists_solution ha (node n k/a)
  exact ⟨fun k ↦ ‖charFun (ν k) (node n k/a)‖,fun k _ _ ↦ ⟨ν k,hν k,rfl⟩⟩
