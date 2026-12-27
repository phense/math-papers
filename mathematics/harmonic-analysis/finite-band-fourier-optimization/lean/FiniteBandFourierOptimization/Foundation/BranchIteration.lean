-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.BranchIteration. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.MultiplierLimit
public import FiniteBandFourierOptimization.Foundation.RootGeometry

/-!
# The square root by positivity-preserving iteration
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Causal

def branch : ℕ → ℂ → ℂ
  | 0, _ => 1
  | n+1,z => (1/2:ℝ) • (1+z*branch n z*branch n z)

variable {Z : ℝ → ℂ} {z : ℂ}

theorem weight_identity (z : ℂ) :
    weight z = (1/2:ℝ) • (1 + z*weight z*weight z) := by
  rw [← child_product,Complex.real_smul]
  unfold child weight
  have hn := weight_nonzero z
  push_cast
  field_simp
  ring

theorem branch_bound (hz : ‖z‖ ≤ 1) (n : ℕ) : ‖branch n z‖ ≤ 1 := by
  induction n with
  | zero => simp [branch]
  | succ n ih =>
    rw [branch,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have he := norm_add_le (1:ℂ) (z*branch n z*branch n z)
    rw [norm_one,norm_mul,norm_mul] at he
    have hh := (mul_le_of_le_one_left (norm_nonneg _) hz).trans ih
    have hb := (mul_le_of_le_one_left (norm_nonneg _) hh).trans ih
    linarith only [he,hb]

theorem branch_error (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖branch n z-weight z‖ ≤ ‖z‖^n * 2 := by
  induction n with
  | zero =>
    rw [branch,pow_zero,one_mul]
    exact (norm_sub_le _ _).trans (by rw [norm_one];linarith only [weight_bound z])
  | succ n ih =>
    have he : branch (n+1) z-weight z =
        (1/2:ℝ) • (z*(branch n z-weight z)*(branch n z+weight z)) := by
      rw [branch]
      conv_lhs => rhs;rw [weight_identity]
      rw [← smul_sub]
      congr 1
      ring
    have hh := (norm_add_le (branch n z) (weight z)).trans <|
      show ‖branch n z‖ + ‖weight z‖ ≤ 2 by linarith only [branch_bound hz n, weight_bound z]
    rw [he,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),norm_mul,norm_mul,pow_succ]
    have ha := mul_le_mul (mul_le_mul_of_nonneg_left ih (norm_nonneg z)) hh
      (norm_nonneg _) (by positivity)
    linarith only [ha]

theorem branch_limit (hz : ‖z‖ < 1) :
    Tendsto (fun n ↦ branch n z) atTop (𝓝 (weight z)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hz).mul_const 2
  rw [zero_mul] at hh
  exact squeeze_zero_norm (branch_error hz.le) hh

theorem Keeps.branch_n (hZ : Keeps Z) (n : ℕ) :
    Keeps (fun t ↦ branch n (Z t)) := by
  induction n with
  | zero => exact Keeps.one
  | succ n ih =>
    exact (Keeps.one.add ((hZ.mul ih).mul ih)).smul (by norm_num : (0:ℝ) ≤ 1/2)

theorem Keeps.root_weight (hZ : Keeps Z) (hu : ∀ t, ‖Z t‖ < 1) :
    Keeps (fun t ↦ weight (Z t)) :=
  Keeps.limit hZ.branch_n (fun n t ↦ branch_bound (hu t).le n) fun t ↦ branch_limit (hu t)

theorem Keeps.child (hZ : Keeps Z) (hu : ∀ t, ‖Z t‖ < 1) :
    Keeps (fun t ↦ Causal.child (Z t)) := by
  simp only [child_product]
  exact hZ.mul (hZ.root_weight hu)

end Causal

end MathPapers.FiniteBandFourierOptimization
