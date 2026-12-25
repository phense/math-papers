module

public import MersennePrimes.LogCutoffProduct
public import MersennePrimes.LogCutoffSplit
import Mathlib.Tactic

/-! Uniform discounted counts using only factors of the actual order within the test interval. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

@[expose] def cutoffOrderFactors (X : ℝ) (q : ℕ) :=
  (cutoffPrimes X).filter fun l ↦ l ∣ orderOf (2 : ZMod q)

open scoped Classical in
theorem cutoffOrder_comparison {X s : ℝ} (hx : 1 < X) (hs : 0 ≤ s) (hu : s ≤ 1) :
    ∑ q ∈ orderDyad X, s^(cutoffOrderFactors X q).card ≤
      ∑ q ∈ orderDyad X, divisorDiscount s (cutoffPrimes X) q +
        ∑ l ∈ cutoffPrimes X, ((splitDyad l X).card:ℝ) := by
  let S := cutoffPrimes X
  have he : ∑ l ∈ S, ((splitDyad l X).card:ℝ) =
      ∑ q ∈ orderDyad X, ∑ l ∈ S, if splitTest l q then (1:ℝ) else 0 := by
    rw [sum_comm (s := orderDyad X)]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [he,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  by_cases h : ∀ l ∈ S, ¬splitTest l q
  · have hh : S.filter (fun l ↦ l ∣ q-1) ⊆ cutoffOrderFactors X q := by
      intro l hl
      obtain ⟨hl,hd⟩ := mem_filter.mp hl
      have hp := ((mem_orderDyad (zero_le_one.trans hx.le)).mp hq).1
      have hm := (divisor_test_alternative ((mem_cutoffPrimes hx).mp hl).1 hp hd).resolve_right
        (h l hl)
      exact mem_filter.mpr ⟨hl,Nat.dvd_of_mem_primeFactors hm⟩
    exact (pow_le_pow_of_le_one hs hu (card_le_card hh)).trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ by split <;> norm_num))
  push Not at h
  obtain ⟨l,hl,h⟩ := h
  have h1 : (1:ℝ) ≤ ∑ l ∈ S, if splitTest l q then (1:ℝ) else 0 := by
    simpa only [h,↓reduceIte] using single_le_sum (f := fun l ↦
      if splitTest l q then (1:ℝ) else 0) (fun _ _ ↦ by split <;> norm_num) hl
  exact (pow_le_one₀ hs hu).trans (h1.trans
    (le_add_of_nonneg_left (by unfold divisorDiscount; positivity)))

theorem cutoffOrder_dyad (hi : SplittingEstimate 1) (hf : SiftEstimate)
    (hh : PrimeHarmonicEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ∑ q ∈ orderDyad X, s^(cutoffOrderFactors X q).card ≤
        C*(X/log X)*cutoffRatio X^(1-s) := by
  obtain ⟨A,hA,h1⟩ := cutoffPrimes_sift hf hh
  obtain ⟨B,hB,h2⟩ := cutoffPrimes_split hi
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [h1,h2,cutoffRatio_error,eventually_gt_atTop 1] with X ha hb he hx s hs hu
  exact (cutoffOrder_comparison hx hs hu).trans ((add_le_add (ha s hs hu)
    (hb.trans (mul_le_mul_of_nonneg_left (he s hs) hB.le))).trans_eq (by ring))

end MersennePrimes
