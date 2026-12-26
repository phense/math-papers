module

public import MersennePrimes.AuriClean
public import MersennePrimes.OddSlice
import Mathlib.Tactic

/-! Avoid both small orders and a short interval of rough divisors. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

@[expose] def fiveGap (η δ X : ℝ) :=
  fiveClean η X \ (earlyOrders X (X^(1/2-δ/2)) ∪ oddTestSlice η X (X^(1/2-δ)) (X^(2*δ)))

theorem five_gap_lower :
    ∃ η δ c : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < c ∧
      ∀ᶠ X : ℝ in atTop, c*(X/(log X)^2) ≤ ((fiveGap η δ X).card:ℝ) := by
  obtain ⟨η,c,hη,hu,hc,h⟩ := five_clean_lower
  have hc' : 0 < c/4 := by positivity
  obtain ⟨δ,hd,hd',hs⟩ := oddTestSlice_small hη hu hc'
  refine ⟨η,δ,c/2,hη,hu,hd,hd',half_pos hc,?_⟩
  filter_upwards [h,hs,earlyOrders_small (half_pos hd) hc',eventually_gt_atTop 1] with X hl hs he hx
  have hx0 := zero_lt_one.trans hx
  let D := X^(1/2-δ)
  have hD : 1 ≤ D := one_le_rpow hx.le (by linarith)
  have hh : D*X^(2*δ) ≤ X^(3/4:ℝ) := by
    unfold D
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have ht : (fiveClean η X).card ≤ (fiveGap η δ X).card +
      ((earlyOrders X (X^(1/2-δ/2))).card+(oddTestSlice η X D (X^(2*δ))).card) := by
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (card_union_le _ _) _)
  have ht' := Nat.cast_le (α := ℝ) |>.mpr ht
  simp only [Nat.cast_add] at ht'
  linarith [hs D hD hh]

end MersennePrimes
