module

public import MersennePrimes.SevenSquare
import Mathlib.Tactic

/-! Remove repeated prime factors while retaining the main order of the lower bound. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

@[expose] def sevenClean (η X : ℝ) :=
  (sevenWindow X (sevenTests (X^η))).filter fun q ↦ Squarefree (q/2)

theorem seven_injective {X : ℝ} (hx : 8 ≤ X) {S : Finset ℕ} {a b : ℕ}
    (ha : a ∈ sevenWindow X S) (hb : b ∈ sevenWindow X S) (he : a/2 = b/2) : a = b := by
  have ha' := (seven_half hx ha).2.2.2.1
  have hb' := (seven_half hx hb).2.2.2.1
  omega

theorem seven_clean_loss {X : ℝ} (hx : 8 ≤ X) (η : ℝ) :
    (sevenWindow X (sevenTests (X^η))).card ≤
      (sevenClean η X).card + (largeSquares X ⌊X^η⌋₊).card := by
  let T := sevenWindow X (sevenTests (X^η))
  have hs : T.card ≤ (sevenClean η X).card + (T \ sevenClean η X).card := by
    rw [add_comm]
    exact card_le_card_sdiff_add_card
  refine hs.trans (Nat.add_le_add_left (card_le_card_of_injOn (fun q ↦ q/2) ?_ ?_) _)
  · intro q hq
    obtain ⟨h,hh⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨_,hu,h3,_⟩ := seven_half hx h
    have hx0 : 0 < X := by linarith
    refine largeSquares_cover (by omega : 0 < q/2) hu.le (fun l hl ↦ ?_) ?_
    · exact (Nat.floor_lt (by positivity)).mpr (seven_rough_factor hx h hl)
    · exact fun he ↦ hh (mem_filter.mpr ⟨h,he⟩)
  · intro a ha b hb he
    exact seven_injective hx (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 he

theorem seven_clean_lower :
    ∃ η c : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < c ∧ ∀ᶠ X : ℝ in atTop,
      c*(X/(log X)^2) ≤ ((sevenClean η X).card:ℝ) := by
  obtain ⟨η,c,hη,hη',hc,h⟩ := seven_rough_lower
  refine ⟨η,c/2,hη,hη',half_pos hc,?_⟩
  filter_upwards [h,largeSquares_loss hη (half_pos hc),eventually_ge_atTop (8:ℝ)]
    with X he hs hx
  have hh := Nat.cast_le (α := ℝ) |>.mpr (seven_clean_loss hx η)
  rw [Nat.cast_add] at hh
  linarith

end MersennePrimes
