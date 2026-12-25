module

public import MersennePrimes.DuneIdentity
import Mathlib.Tactic

/-! A uniform upper estimate for the discarded reciprocal weight. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

theorem duneMass {H B : ℕ} (ht : 0 < H) (hu : H ≤ B) {S : Finset ℕ}
    (hs : ∀ p ∈ S, H < p ∧ p ≤ B) {A : ℝ} (ha : 0 ≤ A)
    (hc : ∀ k ∈ Icc H B, (((S.filter (fun p ↦ p ≤ k)).card):ℝ) ≤ A*k) :
    ∑ p ∈ S, (1:ℝ)/p ≤ A*(1+log (B/H)) := by
  have hh : 0 < B := ht.trans_le hu
  have hb := hc B (mem_Icc.mpr ⟨hu,le_rfl⟩)
  rw [filter_true_of_mem (fun p hp ↦ (hs p hp).2)] at hb
  have he := (div_le_iff₀ (by positivity : 0 < (B:ℝ))).mpr hb
  have hf : (∑ p ∈ S, (1:ℝ)/p) - S.card/B ≤ A*(log B-log H) := by
    rw [← duneIdentity hs,← sum_Ico_sub (fun k : ℕ ↦ log k) hu,mul_sum]
    refine sum_le_sum fun k hk ↦ ?_
    have hp := ht.trans_le (mem_Ico.mp hk).1
    have hc' := hc k (mem_Icc.mpr ⟨(mem_Ico.mp hk).1,(mem_Ico.mp hk).2.le⟩)
    rw [Nat.cast_add,Nat.cast_one]
    exact (mul_le_mul_of_nonneg_right hc' (coveStep_bound hp).1).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (duneStep hp) ha)
  rw [log_div (by positivity) (by positivity)]
  linarith

end MersennePrimes
