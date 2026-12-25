module

public import MersennePrimes.AuriConflict
import Mathlib.Tactic

/-! Keep the rough quarter predecessors squarefree and remove all intrinsic divisors. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

@[expose] def fiveClean (η X : ℝ) :=
  (fivePrimes η X).filter fun q ↦
    Squarefree (q/4) ∧ (4*(q/4)).Coprime (mersenne (4*(q/4)))

theorem five_scaled_power {η X : ℝ} (hη : 0 < η) (hx : 2 ≤ X) :
    (2*X)^(η/2) ≤ X^η := by
  have hx0 : 0 < X := by linarith
  calc
    _ ≤ (X^2)^(η/2) := Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
    _ = _ := by
      rw [← Real.rpow_two,← Real.rpow_mul hx0.le,show 2*(η/2) = η by ring]

theorem five_clean_loss {η X : ℝ} (hη : 0 < η) (hx : 8 ≤ X)
    (hz : 15 ≤ (2*X)^(η/2)) :
    (fivePrimes η X).card ≤ (fiveClean η X).card +
      ((largeSquares X ⌊X^η⌋₊).card + (sharedFactorSet (η/2) (2*X)).card) := by
  let L := largeSquares X ⌊X^η⌋₊
  let B := sharedFactorSet (η/2) (2*X)
  have he : fivePrimes η X \ fiveClean η X ⊆
      L.image (fun n ↦ 4*n+1) ∪ B.image (fun n ↦ n+1) := by
    intro q hq
    obtain ⟨h,hh⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨_,_,hu,_,he,_,ho,hn,hN,hf⟩ := five_quarter hx h
    have hx0 : 0 < X := by linarith
    by_cases hs : Squarefree (q/4)
    · have hq' : ((4*(q/4):ℕ):ℝ) ≤ 2*X :=
        (Nat.cast_le.mpr (by omega : 4*(q/4) ≤ q)).trans hu
      have hbad : ¬ (4*(q/4)).Coprime (mersenne (4*(q/4))) :=
        fun hc ↦ hh (mem_filter.mpr ⟨h,hs,hc⟩)
      exact mem_union_right _ (mem_image.mpr ⟨4*(q/4),four_shared_cover hz ho
        (freeThrough_mono (five_scaled_power hη (by linarith : 2 ≤ X)) hf) hq' hbad,he.symm⟩)
    refine mem_union_left _ (mem_image.mpr ⟨q/4,largeSquares_cover hn hN.le ?_ hs,he.symm⟩)
    intro l hl
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hl
    exact (Nat.floor_lt (by positivity)).mpr (hf l hp hd)
  rw [add_comm]
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right
    ((card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))) _)

theorem five_clean_lower :
    ∃ η c : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < c ∧ ∀ᶠ X : ℝ in atTop,
      c*(X/(log X)^2) ≤ ((fiveClean η X).card:ℝ) := by
  obtain ⟨η,c,hη,hu,hc,h⟩ := five_primes_lower
  have ht : Tendsto (fun X : ℝ ↦ 2*X) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have he := (tendsto_rpow_atTop (half_pos hη)).eventually (eventually_ge_atTop 15)
  refine ⟨η,c/2,hη,hu,half_pos hc,?_⟩
  filter_upwards [h,largeSquares_loss hη (by positivity : 0 < c/4),
    ht.eventually (sharedFactor_small (half_pos hη) (by positivity : 0 < c/8)),
    ht.eventually he,eventually_ge_atTop (8:ℝ)] with X hl hs hb hz hx
  have hx0 : 0 < X := by linarith
  have hp := log_pos (show 1 < X by linarith)
  have hw : 2*X/(log (2*X))^2 ≤ 2*(X/(log X)^2) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hp.le (log_le_log hx0 (by linarith)) _)
  have hm := Nat.cast_le (α := ℝ) |>.mpr (five_clean_loss hη hx hz)
  simp only [Nat.cast_add] at hm
  linarith only [hm,hl,hs,hb,mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ c/8)]

end MersennePrimes
