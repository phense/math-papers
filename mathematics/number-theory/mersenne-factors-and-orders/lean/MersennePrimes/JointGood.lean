module

public import MersennePrimes.JointShare
import Mathlib.Tactic

/-! One threshold works simultaneously for every desired positive relative proportion. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem jointBad_complement (x ε : ℝ) :
    (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ ((mersenne p).minFac:ℝ) ≤ (p:ℝ)^(1+ε))).card:ℝ) +
    (((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ (p:ℝ)^(1+ε) < ((mersenne p).minFac:ℝ))).card:ℝ) =
      ⌊x⌋₊.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  norm_cast
  simpa only [not_le] using card_filter_add_card_filter_not
    (s := Nat.primesLE ⌊x⌋₊) (fun p ↦ ((mersenne p).minFac:ℝ) ≤ (p:ℝ)^(1+ε))

theorem jointGood_share (hw : WeightedUpper) (hi : SiftEstimate)
    (hh : PrimeHarmonicEstimate) (hd : JointDensity) (ht : JointMean) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ < 1 →
      (1-δ)*(⌊x⌋₊.primeCounting:ℝ) ≤
        (((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ (p:ℝ)^(1+c*δ) <
          ((mersenne p).minFac:ℝ))).card:ℝ) := by
  obtain ⟨L,hL,h⟩ := jointBad_share hw hi hh hd ht
  refine ⟨L⁻¹,by positivity,?_⟩
  filter_upwards [h] with x he δ hδ _
  have hx := he (L⁻¹*δ) (by positivity)
  rw [← mul_assoc L,mul_inv_cancel₀ hL.ne',one_mul] at hx
  linarith [jointBad_complement x (L⁻¹*δ)]

end MersennePrimes
