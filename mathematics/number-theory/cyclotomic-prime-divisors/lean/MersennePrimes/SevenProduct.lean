module

public import MersennePrimes.SevenLevel
public import MersennePrimes.PinnedSift
import Mathlib.Tactic

/-! A lower product estimate with the sharp exponent of the logarithm. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem seven_local_lower {w x : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) (hx : 3 ≤ x) :
    exp (-(w/(x-2))) ≤ 1-w*(1/(x-1)) := by
  have h₁ : 0 < x-1 := by linarith
  have h₂ : 0 < x-2 := by linarith
  have h₃ : 0 < w/(x-2)+1 := by positivity
  rw [exp_neg,← one_div]
  refine (one_div_le_one_div_of_le h₃ (Real.add_one_le_exp (w/(x-2)))).trans ?_
  rw [div_le_iff₀ h₃]
  field_simp
  nlinarith [mul_nonneg hw (sub_nonneg.mpr hu)]

theorem seven_reciprocal {S : Finset ℕ} (hs : ∀ l ∈ S, 3 ≤ l) :
    (∑ l ∈ S, 1/((l:ℝ)-2)) ≤ (∑ l ∈ S, 1/(l:ℝ))+4 := by
  have ht := splitCost_tail (by decide : 0 < 1) S fun l h ↦ by have := hs l h; omega
  rw [Nat.cast_one,div_one] at ht
  refine le_trans (b := (∑ l ∈ S, 1/(l:ℝ))+4*(∑ l ∈ S, 1/((l:ℝ)*(l-1:ℝ))))
    ?_ (by linarith)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun l hl ↦ ?_
  have h : (3:ℝ) ≤ l := by exact_mod_cast hs l hl
  have h₁ : 0 < (l:ℝ)-1 := by linarith
  have h₂ : 0 < (l:ℝ)-2 := by linarith
  have h₃ : 0 < (l:ℝ) := by linarith
  field_simp
  nlinarith

theorem seven_product_lower {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
      ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime ∧ 3 ≤ l ∧ (l:ℝ) ≤ X) →
      c/(log X)^w ≤ ∏ l ∈ S, (1-w*residueWeight l) := by
  obtain ⟨M,hM⟩ := primeHarmonic_pinned
  refine ⟨exp (-(w*(M+5))),exp_pos _,?_⟩
  filter_upwards [hM,eventually_gt_atTop 1] with X he hx
  intro S hs
  have hp := log_pos hx
  have hs' : S ⊆ Nat.primesLE ⌊X⌋₊ := fun l hl ↦
    Nat.mem_primesLE.mpr ⟨Nat.le_floor (hs l hl).2.2,(hs l hl).1⟩
  have ht := sum_le_sum_of_subset_of_nonneg (f := fun l : ℕ ↦ 1/(l:ℝ)) hs'
    (fun _ _ _ ↦ by positivity)
  have h : (∑ l ∈ S, 1/((l:ℝ)-2)) ≤ log (log X)+M+5 := by
    refine (seven_reciprocal fun l hl ↦ (hs l hl).2.1).trans ?_
    linarith [(abs_le.mp he).2]
  calc
    _ ≤ exp (-(w*∑ l ∈ S, 1/((l:ℝ)-2))) := by
      rw [Real.rpow_def_of_pos hp,← exp_sub,exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left h hw]
    _ ≤ _ := by
      rw [mul_sum,← sum_neg_distrib,exp_sum]
      apply prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le)
      intro l hl
      rw [mul_one_div,residueWeight_prime (hs l hl).1]
      exact seven_local_lower hw hu (by exact_mod_cast (hs l hl).2.1)

end MersennePrimes
