-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.RootMultiplier. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.BranchIteration

/-!
# The reciprocal root and the constant terms of the two series
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Causal

variable {Z : ℝ → ℂ} {b : ℝ}

theorem Keeps.zero : Keeps (fun _ ↦ 0) := by
  simpa only [zero_smul] using Keeps.one.smul (le_refl (0:ℝ))

theorem Keeps.pow (hZ : Keeps Z) (n : ℕ) : Keeps (fun t ↦ Z t^n) := by
  induction n with
  | zero => simp only [pow_zero];exact Keeps.one
  | succ n ih => simp only [pow_succ];exact ih.mul hZ

theorem Keeps.geometric (hZ : Keeps Z) (n : ℕ) :
    Keeps (fun t ↦ ∑ i ∈ Finset.range n, Z t^i) := by
  induction n with
  | zero => simp only [Finset.range_zero,Finset.sum_empty];exact Keeps.zero
  | succ n ih => simp only [Finset.sum_range_succ];exact ih.add (hZ.pow n)

theorem Keeps.resolvent (hZ : Keeps Z) (hb : b < 1) (hu : ∀ t, ‖Z t‖ ≤ b) :
    Keeps (fun t ↦ (1-Z t)⁻¹) := by
  have hp := (norm_nonneg _).trans (hu 0)
  have ht := hasSum_geometric_of_lt_one hp hb
  refine Keeps.limit (C:=(1-b)⁻¹) hZ.geometric (fun n t ↦ ?_)
    (fun t ↦ (hasSum_geometric_of_norm_lt_one ((hu t).trans_lt hb)).tendsto_sum_nat)
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (g:=fun i ↦ b^i) (fun i _ ↦ ?_)).trans
  · rw [← ht.tsum_eq]
    exact ht.summable.sum_le_tsum _ (fun i _ ↦ pow_nonneg hp i)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hu t) _

theorem Keeps.root_factor (hZ : Keeps Z) (hb : b < 1) (hu : ∀ t, ‖Z t‖ ≤ b) :
    Keeps (fun t ↦ factor (Z t)) := by
  have hh := hZ.child (fun t ↦ (hu t).trans_lt hb)
  simpa only [factor,Causal.child,sub_sub_cancel] using
    hh.resolvent hb (fun t ↦ (child_bound _).trans (hu t))

theorem Keeps.weight_tail (hZ : Keeps Z) (hu : ∀ t, ‖Z t‖ < 1) :
    Keeps (fun t ↦ weight (Z t) - 1/2) := by
  have hw := hZ.root_weight hu
  have he (z : ℂ) : weight z - 1/2 = (1/2:ℝ) • (z * weight z * weight z) := by
    conv_lhs => lhs;rw [weight_identity]
    rw [smul_add,add_sub_right_comm]
    simp [Complex.real_smul]
  simp only [he]
  exact ((hZ.mul hw).mul hw).smul (by norm_num)

theorem Keeps.factor_tail (hZ : Keeps Z) (hb : b < 1) (hu : ∀ t, ‖Z t‖ ≤ b) :
    Keeps (fun t ↦ factor (Z t) - 1) := by
  have hh := hZ.child (fun t ↦ (hu t).trans_lt hb)
  have he (t : ℝ) : factor (Z t) - 1 = Causal.child (Z t) * factor (Z t) := by
    have := root_nonzero ((hu t).trans_lt hb)
    rw [factor,Causal.child,sub_mul,one_mul,mul_inv_cancel₀ this]
  simp only [he]
  exact hh.mul (hZ.root_factor hb hu)

end Causal

end MathPapers.FiniteBandFourierOptimization
