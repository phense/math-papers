module

public import MersennePrimes.JointPi
public import MersennePrimes.JointGood
import Mathlib.Tactic

/-! A positive telescoping weight that bounds prefix counts by a harmonic sum. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

@[expose] def coveStep (k : ℕ) := 1/(k:ℝ) - 1/((k:ℝ)+1)

theorem coveStep_sum {a b : ℕ} (h : a ≤ b) :
    ∑ k ∈ Ico a b, coveStep k = 1/(a:ℝ) - 1/(b:ℝ) := by
  simpa only [coveStep,Nat.cast_add,Nat.cast_one,neg_sub_neg] using
    sum_Ico_sub (fun k : ℕ ↦ -(1/(k:ℝ))) h

theorem coveStep_filter {a b p : ℕ} (h : a ≤ b) (hh : 0 < p) (hp : p ≤ b) :
    ∑ k ∈ (Ico a b).filter (fun k ↦ p ≤ k), coveStep k ≤ 1/(p:ℝ) := by
  have he : (Ico a b).filter (fun k ↦ p ≤ k) = Ico (max a p) b := by
    ext k
    simp only [mem_filter,mem_Ico,max_le_iff]
    tauto
  rw [he,coveStep_sum (max_le h hp)]
  exact (sub_le_self _ (by positivity)).trans (one_div_le_one_div_of_le
    (by positivity) (Nat.cast_le.mpr (le_max_right _ _)))

theorem coveWeight {a b : ℕ} (h : a ≤ b) {S : Finset ℕ}
    (hs : ∀ p ∈ S, 0 < p ∧ p ≤ b) :
    ∑ k ∈ Ico a b, (((S.filter (fun p ↦ p ≤ k)).card:ℝ)*coveStep k) ≤
      ∑ p ∈ S, (1:ℝ)/p := by
  simp only [← sum_boole,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  refine sum_le_sum fun p hp ↦ ?_
  rw [← sum_filter]
  exact coveStep_filter h (hs p hp).1 (hs p hp).2

end MersennePrimes
