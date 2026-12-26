module

public import MersennePrimes.JointShare
public import MersennePrimes.JointMeanPins
public import MersennePrimes.WeightedPinned
public import MersennePrimes.PinnedSift
import Mathlib.Tactic

/-! Isolate the mixed density input in the estimates for genuine small divisors. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

open scoped Classical

theorem jointScreened_pinned (hd : JointDensity) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, ∀ m : ℕ, 0 < m → (m:ℝ) ≤ jointDepth x →
      ((jointScreened m x).card:ℝ) ≤ L*(x/(log x)^2)*((jointRatio m)^2/(m:ℝ)^2) :=
  jointScreened_uniform weightedUpper_pinned siftEstimate_pinned primeHarmonic_pinned hd

theorem jointPairs_fixed_pinned (hd : JointDensity) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, ∀ m : ℕ, 0 < m → (m:ℝ) ≤ jointDepth x →
      ((jointPairs m x).card:ℝ) ≤ L*(x/(log x)^2)*((jointRatio m)^2/m) :=
  jointPairs_uniform weightedUpper_pinned siftEstimate_pinned primeHarmonic_pinned hd

theorem jointPairs_total_pinned (hd : JointDensity) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, ∀ K : ℕ, 1 ≤ K → (K:ℝ) ≤ jointDepth x →
      ∑ m ∈ Icc 1 K, ((jointPairs m x).card:ℝ) ≤ L*(x/(log x)^2)*(log K+1) :=
  jointPairs_mass weightedUpper_pinned siftEstimate_pinned primeHarmonic_pinned hd jointMean_pinned

theorem jointBad_global_pinned (hd : JointDensity) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, ∀ K : ℕ, 1 ≤ K →
      (((Nat.primesLE ⌊x⌋₊).filter (jointBad K)).card:ℝ) ≤ L*(x/(log x)^2)*(log K+1) :=
  jointBad_global weightedUpper_pinned siftEstimate_pinned primeHarmonic_pinned hd jointMean_pinned

theorem jointBad_real_pinned (hd : JointDensity) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, ∀ T : ℝ, 1 ≤ T →
      (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ ((mersenne p).minFac:ℝ) ≤ T*p)).card:ℝ) ≤
        L*(x/(log x)^2)*log T :=
  jointBad_real weightedUpper_pinned siftEstimate_pinned primeHarmonic_pinned hd jointMean_pinned

theorem jointBad_power_pinned (hd : JointDensity) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, ∀ ε : ℝ, 0 ≤ ε →
      (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ ((mersenne p).minFac:ℝ) ≤
        (p:ℝ)^(1+ε))).card:ℝ) ≤ L*ε*(x/log x) :=
  jointBad_power weightedUpper_pinned siftEstimate_pinned primeHarmonic_pinned hd jointMean_pinned

theorem jointBad_share_pinned (hd : JointDensity) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, ∀ ε : ℝ, 0 ≤ ε →
      (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ ((mersenne p).minFac:ℝ) ≤
        (p:ℝ)^(1+ε))).card:ℝ) ≤ L*ε*(⌊x⌋₊.primeCounting:ℝ) :=
  jointBad_share weightedUpper_pinned siftEstimate_pinned primeHarmonic_pinned hd jointMean_pinned

end MersennePrimes
