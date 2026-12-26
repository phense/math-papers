module

public import MersennePrimes.DiscountSieve
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-! Separate analytic inputs for bounding the reciprocal cost of genuine prime divisors. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

@[expose] def orderDyad (X : ℝ) :=
  (Nat.primesLE ⌊2*X⌋₊).filter fun q : ℕ ↦ X < q

theorem mem_orderDyad {X : ℝ} (hx : 0 ≤ X) {q : ℕ} :
    q ∈ orderDyad X ↔ q.Prime ∧ X < q ∧ (q:ℝ) ≤ 2*X := by
  rw [orderDyad,mem_filter,Nat.mem_primesLE,Nat.le_floor_iff (by positivity)]
  tauto

@[expose] def testLimit (a X : ℝ) := exp ((log X)^a)

@[expose] def splitTest (l q : ℕ) : Prop :=
  l ∣ q-1 ∧ (2 : ZMod q)^((q-1)/l) = 1

open scoped Classical in
@[expose] def splitDyad (l : ℕ) (X : ℝ) :=
  (orderDyad X).filter (splitTest l)

@[expose] def SplittingEstimate (R : ℝ) : Prop :=
  0 < R ∧ R ≤ 1 ∧
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ᶠ X : ℝ in atTop, ∀ l : ℕ, l.Prime → N ≤ l →
    (l:ℝ) ≤ testLimit R X → ((splitDyad l X).card:ℝ) ≤
      C*(X/((l:ℝ)*(l-1:ℝ)*log X)+X^(1-(1/1000000:ℝ)))

@[expose] def SiftEstimate : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ X : ℝ in atTop, ∀ S : Finset ℕ,
    (∀ l ∈ S, l.Prime ∧ 3 ≤ l ∧ (l:ℝ) ≤ X^(1/50:ℝ)) →
      ((missedDivisors (orderDyad X) S).card:ℝ) ≤
        A*(X/log X)*(∏ l ∈ S, (1-1/(l:ℝ)))+B*(X/(log X)^2)

@[expose] def PrimeHarmonicEstimate : Prop :=
  ∃ M : ℝ, ∀ᶠ y : ℝ in atTop,
    |(∑ l ∈ Nat.primesLE ⌊y⌋₊, 1/(l:ℝ))-log (log y)-M| ≤ 1

end MersennePrimes
