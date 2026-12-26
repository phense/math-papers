module

public import MersennePrimes.JointGlobal
public import MersennePrimes.JointAll
import Mathlib.Tactic

/-! A global estimate uniform in the multiplier limit, prior to choosing any exponent. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

open scoped Classical

theorem jointBad_global (hw : WeightedUpper) (hi : SiftEstimate)
    (hh : PrimeHarmonicEstimate) (hd : JointDensity) (ht : JointMean) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, ∀ K : ℕ, 1 ≤ K →
      (((Nat.primesLE ⌊x⌋₊).filter (jointBad K)).card:ℝ) ≤ L*(x/(log x)^2)*(log K+1) := by
  obtain ⟨L,hL,h⟩ := jointBad_dyad hw hi hh hd ht
  let I := {K : ℕ // 1 ≤ K}
  let _ : Nonempty I := ⟨⟨1,le_rfl⟩⟩
  let w (K : I) := log K.val+1
  have hw' (K : I) : 1 ≤ w K :=
    le_add_of_nonneg_left (log_nonneg (Nat.one_le_cast.mpr K.property))
  have hs := dyad_family_filtered (fun K : I ↦ jointBad K.val) w hw' (b := 2) hL
  obtain ⟨C,hC,he⟩ := hs (by
    filter_upwards [h] with x hx K
    rw [Real.rpow_two]
    exact hx K.val K.property)
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with x hx K hk
  simpa only [Real.rpow_two,primeFilteredCount,w] using hx ⟨K,hk⟩

end MersennePrimes
