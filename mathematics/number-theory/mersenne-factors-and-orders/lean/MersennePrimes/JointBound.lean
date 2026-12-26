module

public import MersennePrimes.JointProfile
import Mathlib.Tactic

/-! The total weight of all powers above a single prime ideal. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

@[expose] def jointBump (f : ℝ → ℝ) (F : ℝ) : Prop :=
  0 ≤ F ∧ Function.support f ⊆ Set.Ioo 0 3 ∧ ∀ t : ℝ, 0 ≤ f t ∧ f t ≤ F

theorem jointLog_limit {x : ℝ} (hx : 2 ≤ x) {a : ℕ} (ha : 1 < a) :
    (Nat.log a ⌊3*x⌋₊:ℝ) * log a ≤ log (3*x) := by
  have hb : ⌊3*x⌋₊ ≠ 0 := (Nat.floor_pos.mpr (by linarith : 1 ≤ 3*x)).ne'
  have hu : (a:ℝ)^(Nat.log a ⌊3*x⌋₊) ≤ (⌊3*x⌋₊:ℝ) :=
    by exact_mod_cast Nat.pow_log_le_self a hb
  rw [← log_pow]
  exact log_le_log (by positivity) (hu.trans (Nat.floor_le (by linarith)))

theorem jointProfile_bound {f : ℝ → ℝ} {F x : ℝ} (hf : jointBump f F)
    (hx : 2 ≤ x) {a : ℕ} (ha : 1 < a) :
    0 ≤ jointProfile f x a ∧ jointProfile f x a ≤ log (3*x)*F := by
  have hl := log_nonneg (by exact_mod_cast ha.le : 1 ≤ (a:ℝ))
  rw [jointProfile_finite hf.2.1 hx ha]
  refine ⟨sum_nonneg (fun _ _ ↦ mul_nonneg hl (hf.2.2 _).1),?_⟩
  calc
    _ ≤ ∑ _j ∈ Icc 1 (Nat.log a ⌊3*x⌋₊), log (a:ℝ) * F :=
      sum_le_sum (fun _ _ ↦ mul_le_mul_of_nonneg_left (hf.2.2 _).2 hl)
    _ = (Nat.log a ⌊3*x⌋₊:ℝ) * log a * F := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (jointLog_limit hx ha) hf.1

end MersennePrimes
