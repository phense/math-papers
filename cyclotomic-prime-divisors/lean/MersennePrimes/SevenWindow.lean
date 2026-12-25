module

public import MersennePrimes.SevenBounds
import Mathlib.Tactic

/-! A positive lower bound in each dyad with a common constant for all subsieves. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset ArithmeticFunction Filter

theorem seven_ratio :
    ∀ᶠ X : ℝ in atTop, (16/9)*(X/log X) ≤ 2*X/log (2*X) ∧
      2*X/(log (2*X))^3 ≤ 2*(X/(log X)^3) := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (8*Real.log 2)),
    eventually_gt_atTop 1] with X he hx
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  have hh := log_le_log hx0 (show X ≤ 2*X by linarith)
  have hh' : log (2*X) ≤ 9/8*log X := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    linarith
  constructor
  · refine le_trans (b := 2*X/(9/8*log X)) (le_of_eq ?_)
      (div_le_div_of_nonneg_left (by positivity) (hl.trans_le hh) hh')
    field_simp
    ring
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hl.le hh _)

theorem seven_window :
    ∃ η B : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < B ∧ ∀ᶠ X : ℝ in atTop,
      ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime ∧ 3 ≤ l ∧ (l:ℝ) ≤ X^η) →
        1/10*(X/log X)*sevenProduct S - B*(X/(log X)^3) ≤ ((sevenWindow X S).card:ℝ) := by
  obtain ⟨η,B,hη,hη',hB,h⟩ := seven_bounds
  have ht : Tendsto (fun X : ℝ ↦ 2*X) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  refine ⟨η,3*B,hη,hη',by positivity,?_⟩
  filter_upwards [h,ht.eventually h,seven_ratio,eventually_gt_atTop 1] with X he he' hr hx
  intro S hs
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  have hp : 0 ≤ sevenProduct S := seven_product_nonneg (fun l h ↦
    ⟨(hs l h).1,(hs l h).2.1⟩)
  have hh := (he S hs).2
  have ht' := (he' S (fun l h ↦ ⟨(hs l h).1,(hs l h).2.1,
    (hs l h).2.2.trans (Real.rpow_le_rpow hx0.le (by linarith) hη.le)⟩)).1
  have hcard : ((sevenSift (2*X) S).card:ℝ) ≤
      ((sevenWindow X S).card:ℝ) + ((sevenSift X S).card:ℝ) := by
    norm_cast
    exact card_le_card_sdiff_add_card
  have hmain := mul_le_mul_of_nonneg_right hr.1 hp
  have herr := mul_le_mul_of_nonneg_left hr.2 hB.le
  have h₀ : 0 ≤ X/log X * sevenProduct S := by positivity
  linarith only [hcard,hh,ht',hmain,herr,h₀]

end MersennePrimes
