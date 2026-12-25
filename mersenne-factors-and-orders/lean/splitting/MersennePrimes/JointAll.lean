module

public import MersennePrimes.JointCover
public import MersennePrimes.JointMass
import Mathlib.Tactic

/-! An upper bound for bad exponents on a dyad, uniformly in every positive multiplier limit. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

open scoped Classical

theorem jointDyad_primes (hi : SiftEstimate) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop, ((orderDyad x).card:ℝ) ≤ B*(x/log x) := by
  obtain ⟨A,B,hA,hB,he⟩ := hi
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [he,eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x hs hx hl
  have hx₀ := zero_lt_one.trans hx
  have hv := log_pos hx
  have h := hs ∅ (by simp)
  simp [missedDivisors] at h
  rw [add_mul]
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hx₀.le hv (by nlinarith)) hB.le))

theorem jointDyad_loss {x : ℝ} (hx : 1 < x) {K : ℕ}
    (hz : jointDepth x < K) {B : ℝ} (hB : 0 < B) :
    B*(x/log x) ≤ (B/jointSlice)*(x/(log x)^2)*(log K+1) := by
  have hx₀ := zero_lt_one.trans hx
  have hl := log_pos hx
  have hs := jointSlice_range.1
  unfold jointDepth at hz
  have hh := log_le_log (by positivity) hz.le
  rw [log_rpow hx₀] at hh
  calc
    _ = (B/jointSlice)*(x/(log x)^2)*(jointSlice*log x) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hh.trans (by linarith)) (by positivity)

theorem jointBad_dyad (hw : WeightedUpper) (hi : SiftEstimate)
    (hh : PrimeHarmonicEstimate) (hd : JointDensity) (ht : JointMean) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, ∀ K : ℕ, 1 ≤ K →
      (((orderDyad x).filter (jointBad K)).card:ℝ) ≤ L*(x/(log x)^2)*(log K+1) := by
  obtain ⟨A,hA,h⟩ := jointPairs_mass hw hi hh hd ht
  obtain ⟨B,hB,h'⟩ := jointDyad_primes hi
  refine ⟨max A (B/jointSlice),hA.trans_le (le_max_left _ _),?_⟩
  filter_upwards [h,h',eventually_gt_atTop 1] with x he hf hx K hk
  have hx₀ := zero_lt_one.trans hx
  have hl := log_pos hx
  have hu := log_nonneg (Nat.one_le_cast.mpr hk : (1:ℝ) ≤ K)
  rcases le_or_gt (K:ℝ) (jointDepth x) with hz | hz
  · exact ((jointBad_card hx₀.le K).trans (he K hk hz)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (by positivity))
  refine (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans ?_
  exact (hf.trans (jointDyad_loss hx hz hB)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)) (by positivity))

end MersennePrimes
