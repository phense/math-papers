module

public import MersennePrimes.JointOrderPinned
public import MersennePrimes.JointLimit
public import MersennePrimes.JointEveryOrder
import Mathlib.Tactic

/-! Estimates at all endpoints and the full-density theorem with only the mixed input. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem jointBad_scale_share_pinned (hd : JointDensity) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x → ∀ T : ℝ, 1 ≤ T →
      (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ ((mersenne p).minFac:ℝ) ≤ T*p)).card:ℝ)*log x ≤
        B*log T*(⌊x⌋₊.primeCounting:ℝ) :=
  jointBad_scale_share weightedUpper_pinned siftEstimate_pinned primeHarmonic_pinned hd jointMean_pinned

theorem jointBad_all_pinned (hd : JointDensity) :
    ∃ L : ℝ, 0 < L ∧ ∀ x : ℝ, 2 ≤ x → ∀ ε : ℝ, 0 ≤ ε →
      (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ ((mersenne p).minFac:ℝ) ≤
        (p:ℝ)^(1+ε))).card:ℝ) ≤ L*ε*(⌊x⌋₊.primeCounting:ℝ) :=
  jointBad_all weightedUpper_pinned siftEstimate_pinned primeHarmonic_pinned hd jointMean_pinned

theorem jointOrder_all_pinned (hd : JointDensity) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x →
      (((Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦
        (orderOf (2 : ZMod q)).primeFactors.card ≤ 1)).card:ℝ) ≤ B*(x/(log x)^2) :=
  jointOrder_all weightedUpper_pinned siftEstimate_pinned primeHarmonic_pinned hd jointMean_pinned

theorem jointGood_limit_pinned (hd : JointDensity)
    {g : ℕ → ℝ} (hg : ∀ e : ℝ, 0 < e → ∀ᶠ p : ℕ in atTop, g p ≤ (p:ℝ)^(1+e)) :
    Tendsto (fun x : ℝ ↦
      (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ g p < ((mersenne p).minFac:ℝ))).card:ℝ) /
        ⌊x⌋₊.primeCounting) atTop (𝓝 1) :=
  jointGood_limit weightedUpper_pinned siftEstimate_pinned primeHarmonic_pinned hd jointMean_pinned hg

end MersennePrimes
