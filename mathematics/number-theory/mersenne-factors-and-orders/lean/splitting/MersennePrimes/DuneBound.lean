module

public import MersennePrimes.DuneBad
import Mathlib.Tactic

/-! Uniform quadratic loss in the ratio of logarithms, including the boundary term. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

theorem duneBound {L : ℝ} (hl : 0 < L) (hi : DuneInput L) :
    ∀ᶠ H : ℕ in atTop, ∀ B : ℕ, H ≤ B →
      duneLoss H B ≤ L*log ((B:ℝ)/H)*(1+log ((B:ℝ)/H))/(log H)^2 := by
  filter_upwards [duneBad_bound hl hi,eventually_gt_atTop 1] with H hh ht B hb
  have hp : (1:ℝ) < H := by exact_mod_cast ht
  have hx : 0 ≤ log ((B:ℝ)/H) :=
    log_nonneg ((one_le_div (by linarith)).mpr (Nat.cast_le.mpr hb))
  have hg (p : ℕ) (h : p ∈ duneBad H B) : H < p ∧ p ≤ B :=
    ⟨(mem_filter.mp h).2.1,(Nat.mem_primesLE.mp (mem_filter.mp h).1).1⟩
  rw [duneLoss,← div_mul_eq_mul_div]
  exact duneMass (by omega) hb hg (by positivity) (hh B hb)

theorem duneBound_relative {L : ℝ} (hl : 0 < L) (hi : DuneInput L) :
    ∀ᶠ H : ℕ in atTop, ∀ B : ℕ, H ≤ B → ∀ u : ℝ, 0 ≤ u →
      log B ≤ (1+u)*log H → duneLoss H B ≤ L*u*(u+1/log H) := by
  filter_upwards [duneBound hl hi,eventually_gt_atTop 1] with H hh ht B hb u hu he
  have hp : (1:ℝ) < H := by exact_mod_cast ht
  have hx : 0 ≤ log ((B:ℝ)/H) :=
    log_nonneg ((one_le_div (by linarith)).mpr (Nat.cast_le.mpr hb))
  have hm := log_pos hp
  have h1 : log ((B:ℝ)/H) ≤ u*log H := by
    have hg : 0 < B := by omega
    rw [log_div (by positivity) (by positivity)]
    linarith
  refine (hh B hb).trans (le_trans (div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left h1 hl.le) (add_le_add_right h1 _)
      (by positivity) (by positivity)) (by positivity)) ?_)
  exact le_of_eq (by field_simp; ring)

end MersennePrimes
