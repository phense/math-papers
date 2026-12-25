module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! Smoothed higher powers grouped at one norm, with an explicit last power. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

@[expose] def jointProfile (f : ℝ → ℝ) (x : ℝ) (a : ℕ) :=
  ∑' j : ℕ, if 0 < j then log (a:ℝ) * f (((a^j:ℕ):ℝ)/x) else 0

theorem jointProfile_support {f : ℝ → ℝ} (hf : Function.support f ⊆ Set.Ioo 0 3)
    {x : ℝ} (hx : 2 ≤ x) {a j : ℕ} (h : 3*x ≤ ((a^j:ℕ):ℝ)) :
    f (((a^j:ℕ):ℝ)/x) = 0 := by
  by_contra hn
  exact h.not_gt ((div_lt_iff₀ (by linarith : 0 < x)).mp (hf hn).2)

theorem jointProfile_finite {f : ℝ → ℝ} (hf : Function.support f ⊆ Set.Ioo 0 3)
    {x : ℝ} (hx : 2 ≤ x) {a : ℕ} (ha : 1 < a) :
    jointProfile f x a =
      ∑ j ∈ Icc 1 (Nat.log a ⌊3*x⌋₊), log (a:ℝ) * f (((a^j:ℕ):ℝ)/x) := by
  unfold jointProfile
  rw [tsum_eq_sum (s := Icc 1 (Nat.log a ⌊3*x⌋₊)) ?_]
  · refine sum_congr rfl fun j hj ↦ ?_
    exact ite_eq_left (mem_Icc.mp hj).1
  intro j hj
  split
  next hp =>
    have hu : 3*x ≤ ((a^j:ℕ):ℝ) := by
      by_contra! h
      exact hj (mem_Icc.mpr ⟨hp,Nat.le_log_of_pow_le ha (Nat.le_floor h.le)⟩)
    rw [jointProfile_support hf hx hu,mul_zero]
  · rfl

theorem jointProfile_zero {f : ℝ → ℝ} (hf : Function.support f ⊆ Set.Ioo 0 3)
    {x : ℝ} (hx : 2 ≤ x) {a : ℕ} (ha : 1 < a) (hu : 3*x < (a:ℝ)) :
    jointProfile f x a = 0 := by
  rw [jointProfile_finite hf hx ha,Nat.log_of_lt (Nat.floor_lt (by linarith) |>.mpr hu)]
  simp

theorem jointProfile_single {f : ℝ → ℝ} (hf : Function.support f ⊆ Set.Ioo 0 3)
    {x : ℝ} (hx : 2 ≤ x) {a : ℕ} (ha : 1 < a) (hu : 3*x < (a:ℝ)^2) :
    jointProfile f x a = log (a:ℝ) * f ((a:ℝ)/x) := by
  unfold jointProfile
  rw [tsum_eq_single 1]
  · simp
  intro j hj
  split
  next hp =>
    have hu' : 3*x ≤ ((a^j:ℕ):ℝ) := by
      push_cast
      exact hu.le.trans (pow_le_pow_right₀ (by exact_mod_cast ha.le) (by omega))
    rw [jointProfile_support hf hx hu',mul_zero]
  · rfl

end MersennePrimes
