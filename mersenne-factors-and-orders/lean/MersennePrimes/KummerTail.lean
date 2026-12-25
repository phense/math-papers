module

public import MersennePrimes.KummerBand
import Mathlib.Tactic

/-! Telescoping the uniform main term over the test primes. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem splitCost_tail {N : ℕ} (hn : 0 < N) (S : Finset ℕ) (hs : ∀ l ∈ S, N < l) :
    ∑ l ∈ S, 1/((l:ℝ)*(l-1:ℝ)) ≤ 1/(N:ℝ) := by
  let f (n : ℕ) := 1/((n:ℝ)-1)
  let K := S.sup id + N + 1
  have he : N+1 ≤ K := Nat.add_le_add_right (Nat.le_add_left _ _) _
  have hi : S ⊆ Ico (N+1) K := fun l hl ↦ mem_Ico.mpr
    ⟨hs l hl, Nat.lt_succ_of_le ((le_sup (f := id) hl).trans (Nat.le_add_right _ _))⟩
  have hp (n : ℕ) (h : n ∈ Ico (N+1) K) : 1 < (n:ℝ) := by
    have := (mem_Ico.mp h).1
    exact_mod_cast (show 1 < n by omega)
  calc
    _ ≤ ∑ l ∈ Ico (N+1) K, 1/((l:ℝ)*(l-1:ℝ)) := by
      exact sum_le_sum_of_subset_of_nonneg hi fun l hl _ ↦
        one_div_nonneg.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr (hp _ hl).le))
    _ = ∑ n ∈ Ico (N+1) K, (f n-f (n+1)) := by
      refine sum_congr rfl fun n h ↦ ?_
      have hn' := hp n h
      have hh : 0 < (n:ℝ)-1 := sub_pos.mpr hn'
      have hn0 : 0 < (n:ℝ) := by linarith
      simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      field_simp
      ring
    _ ≤ _ := by
      have hk : (1:ℝ) < K := by exact_mod_cast (show 1 < K by omega)
      rw [sum_Ico_eq_sub _ he,sum_range_sub' f,sum_range_sub' f,sub_sub_sub_cancel_left]
      exact (sub_le_self _ (by unfold f; exact one_div_nonneg.mpr (by linarith))).trans_eq
        (by simp [f])

theorem splitCost_band (R : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℝ in atTop, ∑ l ∈ testBand R a X, X/((l:ℝ)*(l-1:ℝ)*log X) ≤ X/(log X)^2 := by
  filter_upwards [testLimit_floor ha,eventually_gt_atTop 1] with X he hx
  have hp := log_pos hx
  have hn := Nat.cast_pos (α := ℝ) |>.mp (hp.trans_le he)
  have hh := splitCost_tail hn (testBand R a X) fun l hl ↦
    (Nat.floor_lt (testLimit_pos a X).le).mpr (mem_testBand.mp hl).2.1
  have hx0 := zero_lt_one.trans hx
  calc
    _ = X/log X * ∑ l ∈ testBand R a X, 1/((l:ℝ)*(l-1:ℝ)) := by
      rw [mul_sum]
      exact sum_congr rfl (fun l _ ↦ by simp only [div_eq_mul_inv, mul_inv]; ring)
    _ ≤ X/log X*(1/log X) := mul_le_mul_of_nonneg_left
      (hh.trans (one_div_le_one_div_of_le hp he)) (by positivity)
    _ = _ := by field_simp

end MersennePrimes
