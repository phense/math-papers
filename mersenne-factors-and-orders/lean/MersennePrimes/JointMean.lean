module

public import MersennePrimes.JointPrefix
import Mathlib.Tactic

/-! The inverse and inverse-square averages of the index correction. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

@[expose] def JointMean : Prop :=
  ∀ M : ℕ, ∑ k ∈ Icc 1 M, (jointRatio k)^2 ≤ 12*M

theorem jointMean_inv (hi : JointMean) {K : ℕ} (hk : 1 ≤ K) :
    ∑ k ∈ Icc 1 K, (jointRatio k)^2/k ≤ 12*(log K+1) := by
  simp_rw [div_eq_mul_inv]
  refine (jointPrefix_weight _ (fun k ↦ (k:ℝ)⁻¹) hi (fun _ _ ↦ by positivity)
    ?_ hk).trans (mul_le_mul_of_nonneg_left (jointPrefix_inv hk) (by norm_num))
  intro k hk'
  exact inv_anti₀ (Nat.cast_pos.mpr hk') (by simp)

theorem jointMean_square (hi : JointMean) {K : ℕ} (hk : 1 ≤ K) :
    ∑ k ∈ Icc 1 K, (jointRatio k)^2/(k:ℝ)^2 ≤ 24 := by
  simp_rw [div_eq_mul_inv]
  refine (jointPrefix_weight _ (fun k ↦ ((k:ℝ)^2)⁻¹) hi (fun _ _ ↦ by positivity) ?_ hk).trans ?_
  · intro k hk'
    have h₀ : (0:ℝ) < k := Nat.cast_pos.mpr hk'
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ h₀.le (by simp) _)
  have := jointPrefix_square hk
  linarith [show 0 ≤ (K:ℝ)⁻¹ by positivity]

end MersennePrimes
