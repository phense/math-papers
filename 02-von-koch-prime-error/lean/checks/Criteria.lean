import VonKochPrimeError.Margins
import VonKochPrimeError.GenericTests
import VonKochPrimeError.TiltedPair
import VonKochPrimeError.Endpoint
import Lean

open Lean Real Filter MathPapers.VonKochPrimeError
open MathPapers.LindelofHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

-- This import stops before any arithmetic validation of the test.
run_cmd do
  for m in (← getEnv).header.moduleNames do
    if [`VonKochPrimeError.PrimeTests, `VonKochPrimeError.Unconditional,
        `PaperLib.NumberTheory.LSeries.RiemannHypothesis,
        `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis,
        `LindelofHypothesis.ArithmeticAverage, `LindelofHypothesis.RationalComparison,
        `LindelofHypothesis.LindelofProof, `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Theorem,
        `OAI.NumberTheory.ExtendedRiemannHypothesis.CriticalLine].any (·.isPrefixOf m) then
      throwError "Unexpected import in the equivalence: {m}"

example :
    (∀ k : ℝ, 0 < k → ∃ᶠ b : ℕ in atTop, ∀ H, RegularH b (b^1) k H →
      ¬ ∃ W, LogWindow (log 2) W ∧ ∀ s ∈ H.carrier,
        log 2 + 2 * exp ((-201/4)*log b) ≤ primeSample
          (mixWindow (pairAverage (log 2)) W) (log (Xval b (b^1))) (log s) (log b / 2)) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
        |(⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x| ≤ C * √x * log x := by
  simpa only [PassesRate,ExcessAt,Nat.cast_ofNat,
    show (1/2-1)*edge 1 = -201/4 by norm_num [edge]] using binary_test_iff_von_koch

example (q J : ℕ) (hq : 1 < q) (hJ : 1 < J) (d : ℝ) :
    (∀ k : ℝ, 0 < k → ∃ᶠ b : ℕ in atTop, ∀ H, RegularH b (b^J) k H →
      ¬ AveragedExcess (pairAverage d) q b (b^J) H) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
        |(⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x| ≤
          C * x ^ (1 - (J - 1 : ℝ) / (2 * J + 197/2)) * log x :=
  pair_test_iff_count d hq hJ

example (A d : ℝ) (q J : ℕ) (hq : 1 < q) (hJ : 0 < J) :
    (∀ k : ℝ, 0 < k → ∀ᶠ b : ℕ in atTop,
      Succeeds (pairAverage d) q J (fun n => (n:ℝ)^((1/2-1)*edge J) * (log n)^A) k b) ↔
    RiemannHypothesis :=
  (eventual_iff_of_lowerOrder hq hJ le_rfl (by norm_num : (1:ℝ)/2 < 1)
    (pair_visible_above d _) (logMargin_order _ _).2).trans quasiRiemannHypothesis_half_iff

example (q : ℕ) (hq : 1 < q) :
    (∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 2 ≤ L → ∀ W : ℝ → ℝ, LogWindow (log q) W →
      let f (p : Nat.Primes) : ℝ := if L ≤ Real.log p.val then
        (((p.val:ℝ)-1)/(p.val:ℝ)^2*Real.log p.val) * W (Real.log p.val) else 0
      Summable f ∧ ∑' p, f p ≤ log q + C*exp (-L/2)) ↔
      ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x →
        |(⌊x⌋₊.primeCounting:ℝ) - TauCeti.Real.logIntegral x| ≤ B * √x * log x :=
  tail_iff_von_koch hq

open Masks

example (q J : ℕ) (hq : 1 < q) (hJ : 0 < J) (d : ℝ) :
    PassesRate point q J (1/2) ↔ PassesRate (tilted (1/2) d) q J (1/2) :=
  (point_iff_count hq hJ le_rfl (by norm_num)).trans
    (tilted_iff_count hq hJ le_rfl (by norm_num) d).symm

-- A single prescribed pair can be blind inside the open right strip.
example : primeMask (tilted (3/4) π) (3/4-Complex.I) = 0 := by
  simpa using tilt_example (3/4)

example (D : DilationMix (Fin 3)) (hs : ∀ i, 0 ≤ D.shift i) (z : ℂ) (hz : z.re ≤ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ 1 ≤ 7 * ‖∑ j, (D.weight j:ℂ) *
      Complex.exp (-(z-1)*((k:ℂ)*D.shift j))‖ := by
  simpa only [Fintype.card_fin,show (2:ℝ)^3-1 = 7 by norm_num,
    scale,primeMask,Complex.ofReal_mul,Complex.ofReal_natCast] using uniform_lower D hs hz

example {ι : Type*} [Fintype ι] (D : DilationMix ι) :
    (∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι →
      PassesRate {D with shift := fun j => k * D.shift j} 2 1 (1/2)) ↔ RiemannHypothesis :=
  powers_iff_rh D (by decide) (by decide)

example {ι : Type*} [Fintype ι] (D : DilationMix ι) (u v : ℝ) (hu : u < v) :
    ∃ a ∈ Set.Ioo u v, ∀ β : ℝ, 1/2 ≤ β → β < 1 → ∀ q J : ℕ, 1 < q → 0 < J →
      (PassesRate {D with shift := fun j => a * D.shift j} q J β ↔
        ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
          |(⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x| ≤ C * x ^ β * log x) := by
  obtain ⟨a,ha,h'⟩ := scale_in_interval D hu
  exact ⟨a,ha,fun _ hl hr _ _ hq hJ => generic_iff_count D h' hq hJ hl hr⟩
