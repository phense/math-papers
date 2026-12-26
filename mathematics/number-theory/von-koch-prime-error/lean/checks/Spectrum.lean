import VonKochPrimeError.Density
import Lean

open Lean Real Set Filter MeasureTheory Asymptotics
open MathPapers.VonKochPrimeError.Spectrum RiemannZeta

run_cmd do
  for m in (← getEnv).header.moduleNames do
    if [`OAI, `LindelofHypothesis, `VonKochPrimeError.PrimeTests,
        `VonKochPrimeError.Unconditional, `VonKochPrimeError.FromPrimes,
        `PaperLib.NumberTheory.LSeries.RiemannHypothesis,
        `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis].any (·.isPrefixOf m) then
      throwError "Unexpected import in the spectral estimates: {m}"

example :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 32 ≤ T → ∀ U A : ℝ,
      ∫ t in A..A+1, ‖∑ z ∈ zetaZerosInBox 0 U \ zetaZerosInBox 0 T,
        (zetaZeroOrder z:ℂ)/z * Complex.exp (Complex.I*z.im*t)‖^2 ≤
        B * (log T)^2 / T := tail_energy

example (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ V : ℝ, 0 ≤ V →
      volume.real {x ∈ Icc X (2*X) | V ≤
        max |Chebyshev.psi x - x| (max |Chebyshev.theta x - x|
          ((|(⌊x⌋₊.primeCounting:ℝ)-TauCeti.Real.logIntegral x|+2)*log x)) / √x} ≤
        C * X * exp (-√(2*π*V)) :=
  large_values rh
