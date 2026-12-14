import VonKochPrimeError
import Lean

open Lean Real Asymptotics Filter MathPapers.VonKochPrimeError

run_cmd do
  for m in (← getEnv).header.moduleNames do
    if [`OneSidedSmoothing, `SignedAbelRemainder, `PointwiseCancellation,
        `VonKochPrimeError.Energy, `VonKochPrimeError.Converse].any (·.isPrefixOf m) then
      throwError "Paper 02 must build without a follow-up package: {m}"
  for m in [`PaperLib.NumberTheory.LSeries.RiemannHypothesis,
            `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis,
            `LindelofHypothesis.LindelofProof,
            `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Theorem,
            `OAI.NumberTheory.ExtendedRiemannHypothesis.CriticalLine] do
    if (← getEnv).header.moduleNames.contains m then
      throwError "Unexpected import in the proof of von Koch: {m}"

example : ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
    s.re = 1/2 := rh_from_prime_sums

example : ∀ x c : ℝ, exp 120 ≤ x → |c| ≤ 2 →
    let B := √x * (log x ^ 2 / (8 * π) - log x / 8)
    |Chebyshev.psi x - x| < B ∧ |Chebyshev.theta x - x| < B ∧
    |(⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x - c| * log x < B :=
  fun _ _ => Unconditional.common_saving

example : ∀ x c : ℝ, exp 400 ≤ x → |c| ≤ 2 →
    let B := √x * (log x ^ 2 / (8 * π) - 17/40 * log x)
    |Chebyshev.psi x - x| < B ∧ |Chebyshev.theta x - x| < B ∧
    |(⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x - c| * log x < B :=
  fun _ _ => Unconditional.strong_saving

example : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
    |(⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x| ≤ C * |√x * log x| := by
  simpa only [isBigO_iff, Real.norm_eq_abs] using Unconditional.isBigO_primeCounting_sub_logIntegral

open MeasureTheory MathPapers.VonKochPrimeError.Spectrum

example :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ V : ℝ, 0 ≤ V →
      volume.real {x ∈ Set.Icc X (2*X) | V ≤ jointError x} ≤
        C * X * exp (-√(2*π*V)) := FromPrimes.large_values

example :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ k : ℕ, 0 < k →
      IntegrableOn (fun x => jointError x^k) (Set.Icc X (2*X)) volume ∧
      ∫ x in Set.Icc X (2*X), jointError x^k ≤ C * X * (2*k).factorial / (2*π)^k :=
  FromPrimes.joint_moments

open MathPapers.LindelofHypothesis

example :
    ∃ C : ℝ, 0 < C ∧ ∀ P T u R : ℝ, 0 < P → 0 ≤ R → 2 ≤ T-u-R →
      ∀ W : ℝ → ℝ, LogWindow P W →
        primeSample W T u R ≤ P + C * exp (-(T-u-R)/2) :=
  FromPrimes.uniform_samples

example : ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 0 < P → ∀ L : ℝ, 2 ≤ L →
    ∀ W : ℝ → ℝ, LogWindow P W →
      Summable (tailTerm L W) ∧ ∑' p, tailTerm L W p ≤ P+C*exp (-L/2) :=
  FromPrimes.unbounded_samples

example (q x : ℝ) (hq : 1 < q) (hx : 0 < x) :
    (∑ p ∈ ⌊x⌋₊.primesLE, ((p:ℝ)-1)/(p:ℝ)^2 * log p *
      ((1 - p/x)^2 - (max 0 (1 - q*p/x))^2)) < log q :=
  FromPrimes.primeSum_lt hq hx

example (q x : ℝ) (hq : 1 < q) (hx : q ≤ x) :
    2/5 * (√q-1) ≤ √x * (log q - Single.primeSum q x) :=
  FromPrimes.primeSum_saving hq hx

example (q N : ℕ) (hq : 1 < q) (hn : 0 < N) :
    (∏ p ∈ N.primesLE, p ^ ((p-1) * (N.factorial / p)^2 *
      ((N-p)^2 - (N-q*p)^2))) < q ^ ((N.factorial * N)^2) :=
  FromPrimes.product_lt hq hn

example (x : ℝ) (hx : 2 < x) : (∫ t in (2:ℝ)..x, Chebyshev.theta t - t) < 0 :=
  FromPrimes.theta_negative hx

example (x : ℝ) (hx : 4 ≤ x) : (∫ t in (2:ℝ)..x, Chebyshev.theta t - t) ≤ -(x*√x/10) :=
  FromPrimes.theta_saving hx

example (q n : ℕ) (hq : 1 < q) (x c : ℝ) (hx : exp 120 ≤ x) (hc : |c| ≤ 2)
    (hn : log x^4 ≤ (q:ℝ)^n) :
    |Chebyshev.psi x - x - Single.estimate q n x| ≤ 3 * √x ∧
    |Chebyshev.theta x - x - Single.estimate q n x| ≤ 3 * √x ∧
    |((⌊x⌋₊.primeCounting:ℝ) - TauCeti.Real.logIntegral x - c)*log x -
      Single.estimate q n x| ≤ 3 * √x :=
  FromPrimes.reconstruct hq hx hc hn

example (q : ℕ) (hq : 1 < q) :
    ∃ c : ℝ, 0 < c ∧
    (∃ᶠ x in atTop, c * (log (log (log x)) / √x) < Single.curvature q ⌊x⌋₊ / x^2) ∧
    (∃ᶠ x in atTop, Single.curvature q ⌊x⌋₊ / x^2 < -(c * (log (log (log x)) / √x))) :=
  FromPrimes.observed_oscillation hq

example (q M : ℝ) (U : ℕ → ℝ) (hq : 1 < q) (hM : 0 ≤ M)
    (h : ∀ i : ℕ, 0 < i →
      |U i - Single.primeSum q ((i:ℝ)^2)| ≤ M/(i:ℝ)^3) :
    Single.squareRead U =O[atTop] (fun x => log x^2/√x) :=
  FromPrimes.square_majorant hq hM h

example :
    ∃ B : ℝ, 0 < B ∧ ∀ {q E : ℝ} {F : ℕ → ℝ} {x c : ℝ},
      exp 120 ≤ x → |c| ≤ 2 → log x^4 ≤ q →
      (∀ i : ℕ, ⌊√(q*x)⌋₊+1 ≤ i → i ≤ ⌊√(q*x)⌋₊+1+2 →
        |F i - Single.primeSum q ((i:ℝ)^2)| ≤ E) →
      let T := -x * Single.squareRead F (q*x)
      let R := B * √x + 256*E*q*x^2
      |Chebyshev.psi x - x - T| ≤ R ∧ |Chebyshev.theta x - x - T| ≤ R ∧
      |((⌊x⌋₊.primeCounting:ℝ) - TauCeti.Real.logIntegral x - c)*log x - T| ≤ R :=
  FromPrimes.one_triple

example (q a C : ℝ) (hq : 1 < q) (ha : 0 < a) (hC : 10 * (√q-1) < C) :
    ∃ U : ℕ → ℝ, (∀ᶠ n : ℕ in atTop,
      √((n:ℝ)^a) * |U n - Single.primeSum q ((n:ℝ)^a)| ≤ C) ∧
      ∀ᶠ n in atTop, log q < U n :=
  FromPrimes.reversed_sign hq ha hC

open scoped Topology

example (q a C : ℝ) (hq : 1 < q) (ha : 0 < a) (hc : 0 ≤ C) :
    (∀ U : ℕ → ℝ, (∀ᶠ n : ℕ in atTop,
      √((n:ℝ)^a) * |U n - Single.primeSum q ((n:ℝ)^a)| ≤ C) →
      ∀ᶠ n in atTop, U n < log q) ↔ C ≤ sInf (Set.range (Single.profile (log q))) :=
  FromPrimes.stable_iff hq ha hc

example (q : ℝ) (hq : 1 < q) :
    (8/3-4*Complex.ramanujanTau) * (√q-1) ≤ Single.threshold q ∧
    Single.threshold q < 8/3 * (√q-1) :=
  FromPrimes.threshold_bounds hq

example (q a w : ℝ) (hq : 1 < q) (ha : 0 < a) :
    ∀ᶠ n in atTop, Single.measuredOrder q a (fun k : ℕ => Single.primeSum q ((k:ℝ)^a)) w n =
      analyticOrderNatAt riemannZeta (1/2+w*Complex.I) :=
  FromPrimes.order_exact hq ha w

example (q w M : ℝ) (hq : 1 < q) (U : ℕ → ℝ)
    (hu : ∀ i : ℕ, 0 < i → |U i - Single.primeSum q ((i:ℝ)^2)| ≤ M/(i:ℝ)^3) :
    ∀ᶠ n in atTop, Single.measuredOrder q 2 U w n =
      analyticOrderNatAt riemannZeta (1/2+w*Complex.I) :=
  FromPrimes.square_order hu hq w

example (q a w : ℝ) (hq : 1 < q) (ha : 0 < a) (U : ℕ → ℝ)
    (hu : Tendsto (Single.noise q a U) atTop (𝓝 0)) :
    ¬ Tendsto (Single.measurement q a U w) atTop (𝓝 0) ↔ riemannZeta (1/2+w*Complex.I) = 0 :=
  FromPrimes.detect hq ha hu w
