import VonKochPrimeError.Readout
import VonKochPrimeError.Observation
import VonKochPrimeError.ObservationOscillation
import Lean

open Lean Real Filter Asymptotics MathPapers.VonKochPrimeError.Single

run_cmd do
  for m in (← getEnv).header.moduleNames do
    if [`OAI, `VonKochPrimeError.PrimeTests, `VonKochPrimeError.FromPrimes,
        `VonKochPrimeError.Unconditional, `VonKochPrimeError.Rate,
        `PaperLib.NumberTheory.LSeries.RiemannHypothesis,
        `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis,
        `LindelofHypothesis.ArithmeticAverage, `LindelofHypothesis.LindelofProof].any
        (·.isPrefixOf m) then
      throwError "Unexpected import in the proof of reconstruction: {m}"

-- At an integer or a nonintegral argument, both endpoints of the
-- reciprocal interpolation have the same polynomial extension.
example (q : ℕ) (hq : 1 < q) (x : ℝ) (hx : 1 ≤ x) :
    let N := (⌊x⌋₊:ℝ)
    2 * (N*(N+1))^2 * (primeSum q N - 2*primeSum q (2*N*(N+1)/(N+(N+1))) +
      primeSum q (N+1)) =
    (∑ p ∈ ⌊x⌋₊.primesLE, ((p:ℝ)-1) * log p) -
      (q:ℝ)^2 * (∑ p ∈ ⌊x/q⌋₊.primesLE, ((p:ℝ)-1) * log p) :=
  curvature_eq hq hx

example (rh : RiemannHypothesis) (x : ℝ) (hx : exp 120 ≤ x) :
    let n := ⌈4 * log (log x) / log 2⌉₊
    |Chebyshev.psi x - x -
      (-x * ∑ j ∈ Finset.range n,
        curvature 2 ⌊(2:ℝ)^(j+1)*x⌋₊ / ((2:ℝ)^(j+1)*x)^2)| ≤ 3 * √x := by
  have he := (le_log_iff_exp_le ((exp_pos _).trans_le hx)).mpr hx
  have hn := (depth_spec (by norm_num : (1:ℝ) < 2) (by linarith : 1 ≤ log x)).1
  exact (reconstruct rh (by decide : 1 < 2) hx (by norm_num : |(0:ℝ)| ≤ 2) hn).1

example (rh : RiemannHypothesis) (q : ℕ) (hq : 1 < q) :
    (fun x : ℝ => curvature q ⌊x⌋₊ / x^2) =o[atTop] (fun x => log x^2/√x) ↔
      (fun x => Chebyshev.psi x - x) =o[atTop] (fun x => √x * log x^2) := by
  have hh := observed_little_iff rh hq (by norm_num : (0:ℝ) < 2)
  unfold observed scale at hh
  simpa only [Real.rpow_two] using hh

example (rh : RiemannHypothesis) (q : ℕ) (hq : 1 < q) :
    ¬ (fun x : ℝ => curvature q ⌊x⌋₊ / x^2) =O[atTop] (fun x => 1/√x) :=
  observed_unbounded rh hq
