module

public import MersennePrimes.RoughPairSum
public import MersennePrimes.LateDivisors
import Mathlib.Tactic

/-! Combine a logarithmic product bound with a gap in the possible divisors. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

@[expose] def earlyOrders (X H : ℝ) :=
  lateDivisors X 0 (Icc 1 ⌊H⌋₊)

theorem earlyOrders_cap {X H : ℝ} (hx : 1 < X) (hh : 0 ≤ H) :
    ((earlyOrders X H).card:ℝ)*log X ≤ H^2 := by
  have he := lateDivisors_cap (H := H) hx 0 (Q := Icc 1 ⌊H⌋₊)
    (fun q hq ↦ (Nat.le_floor_iff hh).mp (mem_Icc.mp hq).2)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at he
  exact he.trans ((mul_le_mul_of_nonneg_right (Nat.floor_le hh) hh).trans_eq (sq H).symm)

theorem earlyOrders_small {δ c : ℝ} (hd : 0 < δ) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop,
      ((earlyOrders X (X^(1/2-δ))).card:ℝ) ≤ c*(X/(log X)^2) := by
  filter_upwards [(isLittleO_log_rpow_atTop (by positivity : 0 < 2*δ)).bound hc,
    eventually_gt_atTop 1] with X he hx
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  rw [Real.norm_of_nonneg hl.le,Real.norm_of_nonneg (by positivity)] at he
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),sq (log X),← mul_assoc]
  refine (mul_le_mul (earlyOrders_cap hx (by positivity : 0 ≤ X^(1/2-δ))) he hl.le
    (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm _ c,← Real.rpow_mul_natCast hx0.le,← Real.rpow_add hx0,
    show (1/2-δ)*((2:ℕ):ℝ)+2*δ = 1 by push_cast; ring,Real.rpow_one]

@[expose] def sevenGap (η δ X : ℝ) :=
  sevenClean η X \ (earlyOrders X (X^(1/2-δ)) ∪ sevenSlice η X (X^(1/2-δ)) (X^(2*δ)))

theorem seven_gap_lower :
    ∃ η δ c : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < c ∧
      ∀ᶠ X : ℝ in atTop, c*(X/(log X)^2) ≤ ((sevenGap η δ X).card:ℝ) := by
  obtain ⟨η,c,hη,hu,hc,h⟩ := seven_clean_lower
  have hc' : 0 < c/4 := by positivity
  obtain ⟨δ,hd,hd',hs⟩ := seven_slice_small hη hu hc'
  refine ⟨η,δ,c/2,hη,hu,hd,hd',half_pos hc,?_⟩
  filter_upwards [h,hs,earlyOrders_small hd hc',eventually_gt_atTop 1] with X hl hs he hx
  have hx0 := zero_lt_one.trans hx
  let D := X^(1/2-δ)
  have hD : 1 ≤ D := one_le_rpow hx.le (by linarith)
  have hh : D*X^(2*δ) ≤ X^(3/4:ℝ) := by
    unfold D
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have ht : (sevenClean η X).card ≤ (sevenGap η δ X).card +
      ((earlyOrders X D).card+(sevenSlice η X D (X^(2*δ))).card) := by
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (card_union_le _ _) _)
  have ht' := Nat.cast_le (α := ℝ) |>.mpr ht
  simp only [Nat.cast_add] at ht'
  linarith [hs D hD hh]

end MersennePrimes
