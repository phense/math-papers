module

public import MersennePrimes.ChoiceAnnuli
import Mathlib.Tactic

/-! The Euler product on arbitrary half-open intervals from an annular mass bound. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem choiceAnnulus_closed {P : Finset ℕ} {g : ℕ → ℝ} {D : ℝ}
    (hd : 0 < D) (hg : ∀ p ∈ P, 0 ≤ g p)
    (hc : ∀ v : ℝ, 1 < v → choiceAnnulus P g v (v^2) ≤ D)
    {w z : ℝ} (hw : 2 ≤ w) (hz : w ≤ z) :
    (∑ p ∈ P.filter (fun p : ℕ ↦ w ≤ p ∧ (p:ℝ) < z), g p) ≤
      2*D + D/log 2 * log (log z/log w) := by
  have hw1 : 1 < w := by linarith
  have hw0 := zero_lt_one.trans hw1
  have hs : 1 < √w := by nlinarith [Real.sq_sqrt hw0.le,Real.sqrt_nonneg w]
  have hu : √w < w := by nlinarith [Real.sq_sqrt hw0.le]
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have hl := log_pos hw1
  have hl' := log_pos (hw1.trans_le hz)
  refine le_trans ?_ ((choiceAnnulus_le hd hg hc hs (hu.le.trans hz)).trans_eq ?_)
  · apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp,h,h'⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hp,hu.trans_le h,h'.le⟩
    exact fun p hp _ ↦ hg p (mem_filter.mp hp).1
  rw [Real.log_sqrt hw0.le,div_div_eq_mul_div, mul_div_right_comm,
    log_mul (by positivity) (by norm_num)]
  linarith only [div_mul_cancel₀ D h2.ne']

theorem choiceAnnulus_product {P : Finset ℕ} {g : ℕ → ℝ} {D : ℝ}
    (hd : 0 < D) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1 - 1/3)
    (hc : ∀ v : ℝ, 1 < v → choiceAnnulus P g v (v^2) ≤ D)
    {w z : ℝ} (hw : 2 ≤ w) (hz : w ≤ z) :
    (∏ p ∈ P.filter (fun p : ℕ ↦ w ≤ p ∧ (p:ℝ) < z), (1-g p)⁻¹) ≤
      exp (6*D) * (log z/log w)^(3*D/log 2) := by
  let T := P.filter (fun p : ℕ ↦ w ≤ p ∧ (p:ℝ) < z)
  have hl := log_pos (show 1 < w by linarith)
  have hl' := log_pos (show 1 < z by linarith)
  calc
    _ ≤ ∏ p ∈ T, exp (3*g p) := by
      apply prod_le_prod₀
      · intro p hp
        have h := (hg p (mem_filter.mp hp).1).2
        exact inv_nonneg.mpr (by linarith)
      intro p hp
      obtain ⟨h,h'⟩ := hg p (mem_filter.mp hp).1
      refine le_trans ?_ (Real.add_one_le_exp (3*g p))
      rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-g p)]
      nlinarith
    _ = exp (3*∑ p ∈ T, g p) := by rw [mul_sum,Real.exp_sum]
    _ ≤ _ := by
      rw [Real.rpow_def_of_pos (by positivity : 0 < log z/log w),← exp_add,exp_le_exp]
      have he := choiceAnnulus_closed hd (fun p h ↦ (hg p h).1) hc hw hz
      unfold T
      rw [mul_div_assoc 3 D]
      linarith only [he]

end MersennePrimes
