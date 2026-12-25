module

public import MersennePrimes.CoveWeight
import Mathlib.Tactic

/-! Harmonic mass from a pointwise lower bound for the prefix counts. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

theorem coveStep_bound {k : ℕ} (hk : 0 < k) :
    0 ≤ coveStep k ∧ log ((k:ℝ)+1) - log k ≤ 2*k*coveStep k := by
  have ht : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by positivity
  have he := log_le_sub_one_of_pos (div_pos (by positivity : 0 < (k:ℝ)+1) hp)
  rw [log_div (by positivity) hp.ne'] at he
  rw [coveStep]
  refine ⟨sub_nonneg.mpr (one_div_le_one_div_of_le hp (by linarith)),he.trans ?_⟩
  field_simp
  nlinarith

theorem coveMass {a b : ℕ} (ha : 0 < a) (h : a ≤ b) {S : Finset ℕ}
    (hs : ∀ p ∈ S, 0 < p ∧ p ≤ b) {L : ℝ} (hl : 0 < L)
    (hc : ∀ k ∈ Ico a b, (k:ℝ) ≤ L*(S.filter (fun p ↦ p ≤ k)).card) :
    log b - log a ≤ 2*L*∑ p ∈ S, (1:ℝ)/p := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (coveWeight h hs) (by positivity : 0 ≤ 2*L))
  rw [← sum_Ico_sub (fun k : ℕ ↦ log k) h,mul_sum]
  refine sum_le_sum fun k hk ↦ ?_
  have ht := coveStep_bound (ha.trans_le (mem_Ico.mp hk).1)
  rw [Nat.cast_add,Nat.cast_one]
  exact ht.2.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hc k hk) (by norm_num : (0:ℝ) ≤ 2)) ht.1).trans_eq
      (by ring))

end MersennePrimes
