import VonKochPrimeError.NoisyPowers
import VonKochPrimeError.ReadOscillation
import Lean

open Lean Real Filter Asymptotics
open MathPapers.VonKochPrimeError.Single

run_cmd do
  for m in (← getEnv).header.moduleNames do
    if [`OAI, `VonKochPrimeError.PrimeTests, `VonKochPrimeError.FromPrimes,
        `VonKochPrimeError.Unconditional, `VonKochPrimeError.Rate,
        `PaperLib.NumberTheory.LSeries.RiemannHypothesis,
        `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis,
        `LindelofHypothesis.ArithmeticAverage, `LindelofHypothesis.LindelofProof].any
        (·.isPrefixOf m) then
      throwError "Unexpected import in the proof for squares: {m}"

noncomputable section

-- Independent expansion of the denominator, order and indices.
def threeSquares (U : ℕ → ℝ) (x : ℝ) : ℝ :=
  let n := ⌊√x⌋₊+1
  let l := 1/((n:ℝ)+2)^2
  let m := 1/((n:ℝ)+1)^2
  let r := 1/(n:ℝ)^2
  ((U n - U (n+1))/(r-m) - (U (n+1) - U (n+2))/(m-l))/(r-l)/x^2

example (q x : ℝ) (n : ℕ) :
    squareValues q n =
      (∑ p ∈ ⌊(n:ℝ)^2⌋₊.primesLE, ((p:ℝ)-1)/(p:ℝ)^2 * log p *
        ((1 - p/(n:ℝ)^2)^2 - max 0 (1 - q*p/(n:ℝ)^2)^2)) ∧
    threeSquares (squareValues q) x = squareRead (squareValues q) x :=
  ⟨rfl,rfl⟩

variable {q M : ℝ} {U : ℕ → ℝ}
variable (hq : 1 < q) (hM : 0 ≤ M)
variable (h : ∀ i : ℕ, 0 < i → |U i - primeSum q ((i:ℝ)^2)| ≤ M/(i:ℝ)^3)
include hq hM h

-- The two signs are separate tests. This version spells out the
-- lower test and the quantifiers for the classical prime error.
example :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atTop, -1 * threeSquares U x ≤ C * (log x^2/√x)) ↔
      ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x →
        |(⌊x⌋₊.primeCounting:ℝ) - TauCeti.Real.logIntegral x| ≤ B * √x * log x :=
  square_iff_von_koch hq hM h (by norm_num : (-1:ℝ) ≠ 0)

example (β k c : ℝ) (hl : 1/2 ≤ β) (hr : β < 1) (hk : 0 ≤ k) :
    threeSquares U =O[atTop] (fun x => log x ^ k * x ^ (β-1)) ↔
      (fun x => (⌊x⌋₊.primeCounting:ℝ) - TauCeti.Real.logIntegral x - c) =O[atTop]
        (fun x => x ^ β * log x ^ (k-1)) :=
  (square_reads hq hM h).count_big_iff hq hl hr hk c

example :
    threeSquares U =o[atTop] (fun x => log x ^ 2 / √x) ↔
      (fun x => (⌊x⌋₊.primeCounting:ℝ) - TauCeti.Real.logIntegral x) =o[atTop]
        (fun x => √x * log x) := by
  have he := (square_reads hq hM h).count_little_iff hq (β := 1/2) le_rfl (by norm_num)
    (by norm_num : (0:ℝ) < 2) 0
  rw [isLittleO_congr EventuallyEq.rfl (strip_half 2),error_half,show (2:ℝ)-1 = 1 by norm_num] at he
  rw [show threeSquares U = squareRead U from rfl]
  unfold scale at he
  simpa only [Real.rpow_two,Real.rpow_one,sub_zero] using he

example :
    ∃ c : ℝ, 0 < c ∧
      (∃ᶠ x in atTop, c * (log (log (log x))/√x) < threeSquares U x) ∧
      (∃ᶠ x in atTop, threeSquares U x < -(c * (log (log (log x))/√x))) :=
  (square_reads hq hM h).oscillation hq

example : ¬ threeSquares U =O[atTop] (fun x => 1/√x) :=
  (square_reads hq hM h).unbounded hq

omit hM in
example : (∀ᶠ n in atTop, U n ≤ log q) ↔ RiemannHypothesis :=
  (Accurate.sign_iff h hq).trans rh_iff_von_koch.symm

omit hq hM h in
example (V : ℕ → ℝ) (x : ℝ) (hx : 9 ≤ x)
    (ha : V (⌊√x⌋₊+1) = 0) (hb : V (⌊√x⌋₊+1+2) = 0) :
    |V (⌊√x⌋₊+1+1)| * x / 9 ≤ |threeSquares V x| :=
  squareRead_lower hx ha hb

end
