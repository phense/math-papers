module

public import MersennePrimes.RoughPairIndices
public import MersennePrimes.RoughConflict
import Mathlib.Tactic

/-! Discard common prime factors before taking the image of the order map. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

@[expose] def primitivePool (η δ X : ℝ) :=
  (sevenGap η δ X).filter fun q ↦ (q/2).Coprime (mersenne (q/2))

theorem primitive_pool_loss {X : ℝ} (hx : 8 ≤ X) (η δ : ℝ) :
    (sevenGap η δ X).card ≤ (primitivePool η δ X).card + (sharedFactorSet η X).card := by
  have hs : (sevenGap η δ X).card ≤ (primitivePool η δ X).card +
      (sevenGap η δ X \ primitivePool η δ X).card := by
    rw [add_comm]
    exact card_le_card_sdiff_add_card
  refine hs.trans (Nat.add_le_add_left (card_le_card_of_injOn (fun q ↦ q/2) ?_ ?_) _)
  · intro q hq
    obtain ⟨h,hh⟩ := Finset.mem_sdiff.mp hq
    exact sharedFactor_cover (by linarith : 0 ≤ X) (seven_gap_parts hx h)
      (fun he ↦ hh (mem_filter.mpr ⟨h,he⟩))
  · intro a ha b hb he
    exact seven_injective hx (mem_filter.mp (seven_gap_clean (Finset.mem_sdiff.mp ha).1)).1
      (mem_filter.mp (seven_gap_clean (Finset.mem_sdiff.mp hb).1)).1 he

theorem primitive_pool_lower :
    ∃ η δ c : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < c ∧
      ∀ᶠ X : ℝ in atTop, c*(X/(log X)^2) ≤ ((primitivePool η δ X).card:ℝ) := by
  obtain ⟨η,δ,c,hη,hu,hd,hd',hc,h⟩ := seven_gap_lower
  refine ⟨η,δ,c/2,hη,hu,hd,hd',half_pos hc,?_⟩
  filter_upwards [h,sharedFactor_small hη (half_pos hc),eventually_ge_atTop (8:ℝ)]
    with X he hs hx
  have hh := Nat.cast_le (α := ℝ) |>.mpr (primitive_pool_loss hx η δ)
  rw [Nat.cast_add] at hh
  linarith

end MersennePrimes
