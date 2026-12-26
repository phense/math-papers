import MersennePrimes.JointCountFull
import MersennePrimes.JointShare
import MersennePrimes.JointMeanPins

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
namespace MersennePrimes
open scoped Classical NumberField
open Real Finset Filter Topology

theorem jointPairs_fixed_full :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, ∀ m : ℕ, 0 < m → (m:ℝ) ≤ jointDepth x →
      ((jointPairs m x).card:ℝ) ≤ L*(x/(log x)^2)*((jointRatio m)^2/m) :=
  jointPairs_uniform weightedUpper_full sift_from_artin harmonic_from_artin jointDensity_full

theorem jointPairs_total_full :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, ∀ K : ℕ, 1 ≤ K → (K:ℝ) ≤ jointDepth x →
      ∑ m ∈ Icc 1 K, ((jointPairs m x).card:ℝ) ≤ L*(x/(log x)^2)*(log K+1) :=
  jointPairs_mass weightedUpper_full sift_from_artin harmonic_from_artin jointDensity_full jointMean_pinned

theorem jointBad_global_full :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, ∀ K : ℕ, 1 ≤ K →
      (((Nat.primesLE ⌊x⌋₊).filter (jointBad K)).card:ℝ) ≤ L*(x/(log x)^2)*(log K+1) :=
  jointBad_global weightedUpper_full sift_from_artin harmonic_from_artin jointDensity_full jointMean_pinned

theorem jointBad_real_full :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, ∀ T : ℝ, 1 ≤ T →
      (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ ((mersenne p).minFac:ℝ) ≤ T*p)).card:ℝ) ≤
        L*(x/(log x)^2)*log T :=
  jointBad_real weightedUpper_full sift_from_artin harmonic_from_artin jointDensity_full jointMean_pinned

theorem jointBad_power_full :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, ∀ ε : ℝ, 0 ≤ ε →
      (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ ((mersenne p).minFac:ℝ) ≤
        (p:ℝ)^(1+ε))).card:ℝ) ≤ L*ε*(x/log x) :=
  jointBad_power weightedUpper_full sift_from_artin harmonic_from_artin jointDensity_full jointMean_pinned

theorem jointBad_share_full :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, ∀ ε : ℝ, 0 ≤ ε →
      (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ ((mersenne p).minFac:ℝ) ≤
        (p:ℝ)^(1+ε))).card:ℝ) ≤ L*ε*(⌊x⌋₊.primeCounting:ℝ) :=
  jointBad_share weightedUpper_full sift_from_artin harmonic_from_artin jointDensity_full jointMean_pinned

end MersennePrimes
