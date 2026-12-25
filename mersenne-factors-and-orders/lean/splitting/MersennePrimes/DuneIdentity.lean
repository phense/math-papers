module

public import MersennePrimes.CoveUniform
import Mathlib.Tactic

/-! Exact summation by parts with a nonnegative difference of reciprocals. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

theorem duneIdentity {H B : ℕ} {S : Finset ℕ}
    (hs : ∀ p ∈ S, H < p ∧ p ≤ B) :
    ∑ k ∈ Ico H B, (((S.filter (fun p ↦ p ≤ k)).card:ℝ)*coveStep k) =
      (∑ p ∈ S, (1:ℝ)/p) - S.card/B := by
  simp only [← sum_boole,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  have he : (S.card:ℝ)/B = ∑ _p ∈ S, (1:ℝ)/B := by
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  rw [he,← sum_sub_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  have hh : (Ico H B).filter (fun k ↦ p ≤ k) = Ico p B := by
    have := (hs p hp).1
    ext k
    simp only [mem_filter,mem_Ico]
    omega
  rw [← sum_filter,hh,coveStep_sum (hs p hp).2]

theorem duneStep {k : ℕ} (hk : 0 < k) :
    (k:ℝ)*coveStep k ≤ log ((k:ℝ)+1) - log k := by
  have ht : (0:ℝ) < k := by positivity
  have he := log_le_sub_one_of_pos (div_pos ht (by positivity : 0 < (k:ℝ)+1))
  rw [log_div ht.ne' (by positivity)] at he
  have hh : (k:ℝ)*coveStep k = 1-k/((k:ℝ)+1) := by
    rw [coveStep]
    field_simp
  rw [hh]
  linarith

end MersennePrimes
