import VonKochPrimeError.SingleCriterion
import Lean

open Lean Real Filter MathPapers.VonKochPrimeError
open MathPapers.LindelofHypothesis

-- Even the reverse directions of these equivalences must precede all
-- arithmetic comparisons, the Gaussian test and any final RH proof.
run_cmd do
  for m in (← getEnv).header.moduleNames do
    if [`OAI, `VonKochPrimeError.PrimeTests, `VonKochPrimeError.FromPrimes,
        `VonKochPrimeError.Unconditional, `VonKochPrimeError.Rate,
        `PaperLib.NumberTheory.LSeries.RiemannHypothesis,
        `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis,
        `LindelofHypothesis.AveragedCriterion, `LindelofHypothesis.ArithmeticAverage,
        `LindelofHypothesis.LindelofProof].any (·.isPrefixOf m) then
      throwError "Unexpected import in the proof for a single window: {m}"

example (P : ℝ) (hp : 0 < P) : LogWindow P (fun u =>
    max 0 (1 - exp u)^2 - max 0 (1 - exp (u+P))^2) := by
  have he : Single.window P = (fun u =>
      max 0 (1 - exp u)^2 - max 0 (1 - exp (u+P))^2) := by
    funext u
    rw [Single.window,Single.ramp,Single.ramp,neg_neg,show -(-u-P) = u+P by ring]
  exact he ▸ Single.admissible hp

example (P : ℝ) (hp : 0 < P) :
    (∀ᶠ t : ℝ in atTop, primeSample (Single.window P) t 0 t ≤ P) ↔
      RiemannHypothesis := by
  simp_rw [← Single.hard_sample hp]
  exact Single.sign_iff_rh hp

example (P β δ : ℝ) (hp : 0 < P) (hd : 0 < δ) (hl : 1/2 ≤ β) (hr : β < 1) :
    (∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∀ᶠ t : ℝ in atTop, ∃ s : ℝ,
      |s-t| ≤ A * exp (-δ*t) ∧ Single.sample P s ≤ P + B * exp ((β-1)*t)) ↔
      ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 → z.re ≤ β :=
  Single.mesh_iff_quasi hp hd hl hr

example (q a : ℝ) (hq : 1 < q) (ha : 0 < a) :
    (∀ᶠ n : ℕ in atTop,
      (∑ p ∈ ⌊(n:ℝ)^a⌋₊.primesLE, ((p:ℝ)-1)/(p:ℝ)^2 * log p *
        ((1 - p/(n:ℝ)^a)^2 - (max 0 (1 - q*p/(n:ℝ)^a))^2)) ≤ log q) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
        |(⌊x⌋₊.primeCounting:ℝ) - TauCeti.Real.logIntegral x| ≤ C * √x * log x :=
  Single.primeSum_iff_von_koch hq ha

example (q k : ℕ) (hq : 1 < q) (hk : 0 < k) :
    (∀ n : ℕ, 0 < n → let N := n^k
      (∏ p ∈ N.primesLE, p ^ ((p-1) * (N.factorial / p)^2 *
        ((N-p)^2 - (N-q*p)^2))) < q ^ ((N.factorial * N)^2)) ↔ RiemannHypothesis :=
  Single.product_iff_rh hq hk

example :
    (∀ x : ℝ, 2 < x → (∫ t in (2:ℝ)..x, Chebyshev.theta t - t) < 0) ↔
      RiemannHypothesis := Single.johnston_iff_rh
