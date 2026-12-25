module

public import MersennePrimes.JointPower
public import MersennePrimes.JointPi
import Mathlib.Tactic

/-! Uniformity in the exponent in the small-factor estimate relative to the primes. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem jointBad_share (hw : WeightedUpper) (hi : SiftEstimate)
    (hh : PrimeHarmonicEstimate) (hd : JointDensity) (ht : JointMean) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, ∀ ε : ℝ, 0 ≤ ε →
      (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ ((mersenne p).minFac:ℝ) ≤
        (p:ℝ)^(1+ε))).card:ℝ) ≤ L*ε*(⌊x⌋₊.primeCounting:ℝ) := by
  obtain ⟨L,hL,h⟩ := jointBad_power hw hi hh hd ht
  refine ⟨4*L,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 32] with x hs hx ε he
  refine (hs ε he).trans ?_
  exact (mul_le_mul_of_nonneg_left (jointPi_lower hx)
    (by positivity : 0 ≤ L*ε)).trans_eq (by ring)

end MersennePrimes
