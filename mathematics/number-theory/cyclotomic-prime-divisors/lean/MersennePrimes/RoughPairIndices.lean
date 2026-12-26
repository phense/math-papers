module

public import MersennePrimes.RoughPairFiber
import Mathlib.Tactic

/-! The savings in the switched sieve recover both logarithms in the count of distinct orders. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem seven_fiber_bound {η δ : ℝ} (hη : 0 < η) (hu : η ≤ 1) (hd : δ ≤ 1/4) :
    ∀ᶠ X : ℝ in atTop, ∀ d ∈ sevenIndices η δ X,
    ((sevenFiber η δ X d).card:ℝ) ≤
      (257/η^2)*(X/(log X)^2)*(1/X^(1/2+δ)) := by
  have hh := (isLittleO_log_rpow_rpow_atTop 2 (show 0 < 1/2-δ by linarith)).bound
    (by positivity : 0 < 257/η^2)
  filter_upwards [hh,seven_multiples_upper hη le_rfl hu,eventually_ge_atTop (8:ℝ)]
    with X hl hb hx d h
  have hx0 : 0 < X := by linarith
  have hp := log_pos (show 1 < X by linarith)
  rcases lt_or_ge (X/d) (X^η) with hy | hy
  · refine (Nat.cast_le (α := ℝ) |>.mpr (seven_fiber_short (δ := δ) hx hy)).trans ?_
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),Real.rpow_two,
      show 1/2-δ = 1-(1/2+δ) by ring,Real.rpow_sub hx0,Real.rpow_one] at hl
    rw [Nat.cast_one]
    calc
      _ ≤ (257/η^2*(X/X^(1/2+δ)))/(log X)^2 := (one_le_div (by positivity)).mpr hl
      _ = _ := by ring
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h
  obtain ⟨hl,_,h₁,_,_,hm,_⟩ := seven_gap_order hx hq
  have hf := ((mem_roughParts hx0.le).mp hm).2.2.2
  refine (Nat.cast_le.mpr (card_le_card (seven_fiber_subset (η := η) (δ := δ) hx _))).trans
    ((hb _ (by omega) hf hy).trans ?_)
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hl.le) (by positivity)

theorem seven_indices_lower :
    ∃ η δ c : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < c ∧
      ∀ᶠ X : ℝ in atTop, c*X^(1/2+δ) ≤ ((sevenIndices η δ X).card:ℝ) := by
  obtain ⟨η,δ,c,hη,hu,hd,hd',hc,h⟩ := seven_gap_lower
  let K := 257/η^2
  have hk : 0 < K := by unfold K; positivity
  refine ⟨η,δ,c/K,hη,hu,hd,hd',by positivity,?_⟩
  filter_upwards [h,seven_fiber_bound hη hu hd',eventually_gt_atTop 1] with X he hb hx
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  have hh := sum_le_sum hb
  rw [seven_fibers_sum,sum_const,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_right _ (by positivity : 0 < K*(X/(log X)^2)*(1/X^(1/2+δ)))
  exact (le_of_eq (show c/K*X^(1/2+δ)*(K*(X/(log X)^2)*(1/X^(1/2+δ))) =
    c*(X/(log X)^2) by field_simp)).trans (he.trans hh)

end MersennePrimes
