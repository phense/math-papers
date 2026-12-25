import MersennePrimes.JointShareFull
import MersennePrimes.JointGood
import MersennePrimes.JointOrders

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
namespace MersennePrimes
open scoped Classical NumberField
open Real Finset Filter Topology

theorem jointGood_share_full :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ < 1 →
      (1-δ)*(⌊x⌋₊.primeCounting:ℝ) ≤
        (((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ (p:ℝ)^(1+c*δ) <
          ((mersenne p).minFac:ℝ))).card:ℝ) :=
  jointGood_share weightedUpper_full sift_from_artin harmonic_from_artin jointDensity_full jointMean_pinned

theorem jointRough_bound_full :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      ((jointRough x).card:ℝ) ≤ B*(x/(log x)^2) :=
  jointRough_bound weightedUpper_full sift_from_artin harmonic_from_artin jointDensity_full jointMean_pinned

theorem jointOrder_dyad_full :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      ((powerOrderDyad x).card:ℝ) ≤ B*(x/(log x)^2) :=
  jointOrder_dyad weightedUpper_full sift_from_artin harmonic_from_artin jointDensity_full jointMean_pinned

theorem jointOrder_count_full :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      (((Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦
        (orderOf (2 : ZMod q)).primeFactors.card ≤ 1)).card:ℝ) ≤ B*(x/(log x)^2) :=
  jointOrder_count weightedUpper_full sift_from_artin harmonic_from_artin jointDensity_full jointMean_pinned

theorem jointPrime_count_full :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      (((Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦
        (orderOf (2 : ZMod q)).Prime)).card:ℝ) ≤ B*(x/(log x)^2) :=
  jointPrime_count weightedUpper_full sift_from_artin harmonic_from_artin jointDensity_full jointMean_pinned

end MersennePrimes
