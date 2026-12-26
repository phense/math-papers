module

public import MersennePrimes.AuriProper
import Mathlib.Tactic

/-! Discard all exceptional power bases using one modulus for each dyadic interval. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

@[expose] def fivePool (η δ X : ℝ) :=
  fiveGap η δ X \ fivePowerLoss (fiveBits η X) (fiveCap η X)

theorem five_pool_gap {η δ X : ℝ} {q : ℕ} (h : q ∈ fivePool η δ X) :
    q ∈ fiveGap η δ X := (Finset.mem_sdiff.mp h).1

theorem five_pool_lower :
    ∃ η δ c : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < c ∧
      ∀ᶠ X : ℝ in atTop, c*(X/(log X)^2) ≤ ((fivePool η δ X).card:ℝ) := by
  obtain ⟨η,δ,c,hη,hu,hd,hd',hc,h⟩ := five_gap_lower
  refine ⟨η,δ,c/2,hη,hu,hd,hd',half_pos hc,?_⟩
  filter_upwards [h,five_bits_large hη,five_cap_small hη hu (half_pos hc)]
    with X hl hb hk
  have hh : (fiveGap η δ X).card ≤ (fivePool η δ X).card + fiveCap η X :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left
      (fivePowerLoss_card (by have := hb.1; omega : 0 < fiveBits η X) _) _)
  have he := Nat.cast_le (α := ℝ) |>.mpr hh
  rw [Nat.cast_add] at he
  linarith

end MersennePrimes
