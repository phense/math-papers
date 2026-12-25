module

public import MersennePrimes.JointOrders
public import MersennePrimes.JointGood
public import MersennePrimes.JointPinned
import Mathlib.Tactic

/-! The mixed density input suffices for the prime proportion and the prime-order bound. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem jointGood_share_pinned (hd : JointDensity) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ < 1 →
      (1-δ)*(⌊x⌋₊.primeCounting:ℝ) ≤
        (((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ (p:ℝ)^(1+c*δ) <
          ((mersenne p).minFac:ℝ))).card:ℝ) :=
  jointGood_share weightedUpper_pinned siftEstimate_pinned primeHarmonic_pinned hd jointMean_pinned

theorem jointRough_bound_pinned (hd : JointDensity) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      ((jointRough x).card:ℝ) ≤ B*(x/(log x)^2) :=
  jointRough_bound weightedUpper_pinned siftEstimate_pinned primeHarmonic_pinned hd jointMean_pinned

theorem jointOrder_dyad_pinned (hd : JointDensity) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      ((powerOrderDyad x).card:ℝ) ≤ B*(x/(log x)^2) :=
  jointOrder_dyad weightedUpper_pinned siftEstimate_pinned primeHarmonic_pinned hd jointMean_pinned

theorem jointOrder_count_pinned (hd : JointDensity) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      (((Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦
        (orderOf (2 : ZMod q)).primeFactors.card ≤ 1)).card:ℝ) ≤ B*(x/(log x)^2) :=
  jointOrder_count weightedUpper_pinned siftEstimate_pinned primeHarmonic_pinned hd jointMean_pinned

theorem jointPrime_count_pinned (hd : JointDensity) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      (((Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦
        (orderOf (2 : ZMod q)).Prime)).card:ℝ) ≤ B*(x/(log x)^2) :=
  jointPrime_count weightedUpper_pinned siftEstimate_pinned primeHarmonic_pinned hd jointMean_pinned

end MersennePrimes
