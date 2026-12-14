import VonKochPrimeError.MeasuredOrder
import VonKochPrimeError.GapRange
import Lean

open Lean Real Filter
open scoped Topology
open MathPapers.VonKochPrimeError.Single

run_cmd do
  for m in (← getEnv).header.moduleNames do
    if [`OAI, `VonKochPrimeError.PrimeTests, `VonKochPrimeError.FromPrimes,
        `VonKochPrimeError.Unconditional, `VonKochPrimeError.Rate,
        `PaperLib.NumberTheory.LSeries.RiemannHypothesis,
        `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis,
        `LindelofHypothesis.ArithmeticAverage, `LindelofHypothesis.LindelofProof].any
        (·.isPrefixOf m) then
      throwError "Unexpected import in the proof for frequencies: {m}"

noncomputable section

-- All three expressions use only elementary functions and finite sums.
def primeData (q a : ℝ) (k : ℕ) : ℝ :=
  let x := (k:ℝ)^a
  ∑ p ∈ ⌊x⌋₊.primesLE, ((p:ℝ)-1)/(p:ℝ)^2 * log p *
    ((1-p/x)^2 - max 0 (1-q*p/x)^2)

def weightedData (q a : ℝ) (U : ℕ → ℝ) (w : ℝ) (n : ℕ) : ℂ :=
  ((n^2:ℕ):ℝ)⁻¹ • ∑ j ∈ Finset.range (n^2),
    let t := (n:ℝ)+n*((j:ℝ)/((n^2:ℕ):ℝ))
    let k := ⌊exp (t/a)⌋₊
    ((√((k:ℝ)^a)*(log q-U k)-8/3*(exp (log q/2)-1) : ℝ):ℂ) *
      Complex.exp (((-w*t:ℝ):ℂ)*Complex.I)

def oneCopy (q w : ℝ) : ℂ :=
  let ρ : ℂ := 1/2+w*Complex.I
  let z : ℂ := 1/2-w*Complex.I
  2 * (1/(ρ*(ρ+1))) * ((Complex.exp (z*log q)-1)/z)

variable {q a C : ℝ} {U : ℕ → ℝ}

example (hq : 1 < q) (ha : 0 < a) (hc : 0 ≤ C) :
    (∀ U : ℕ → ℝ, (∀ᶠ n : ℕ in atTop, √((n:ℝ)^a) * |U n - primeData q a n| ≤ C) →
      ∀ᶠ n in atTop, U n < log q) ↔
      RiemannHypothesis ∧ C ≤ sInf (Set.range (profile (log q))) :=
  stable_iff hq ha hc

example (hq : 1 < q) (ha : 0 < a) (hc : 0 ≤ C) (h : threshold q < C) :
    (∀ᶠ n : ℕ in atTop, √((n:ℝ)^a) * |primeData q a n + C / √((n:ℝ)^a) -
      primeData q a n| ≤ C) ∧ ∃ᶠ n in atTop, log q < primeData q a n + C / √((n:ℝ)^a) :=
  above_threshold hq ha hc h

example (rh : RiemannHypothesis) (hq : 1 < q) :
    threshold q < 8/3 * (√q - 1) ∧
    ∀ᶠ x in atTop, threshold q < √x * (log q - primeSum q x) :=
  ⟨threshold_lt_average rh hq,threshold_strict rh hq⟩

example (rh : RiemannHypothesis) (hq : 1 < q) (ha : 0 < a)
    (hu : Tendsto (noise q a U) atTop (𝓝 0)) (w : ℝ) :
    ¬ Tendsto (weightedData q a U w) atTop (𝓝 0) ↔ riemannZeta (1/2+w*Complex.I) = 0 :=
  detect rh hq ha hu w

example (rh : RiemannHypothesis) (hq : 1 < q) (ha : 0 < a)
    (hu : ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in atTop, √((n:ℝ)^a) * |U n - primeData q a n| ≤ C)
    (w : ℝ) : Tendsto (weightedData q a U w) atTop
      (𝓝 ((analyticOrderNatAt riemannZeta (1/2+w*Complex.I):ℂ) * oneCopy q w)) := by
  have he := measure_limit rh hq ha (noise_limit ha hu) w
  rw [atom_order rh (log_pos hq),singleAtom,critical_im] at he
  exact he

example (rh : RiemannHypothesis) (hq : 1 < q) (ha : 0 < a) (w : ℝ) :
    ∀ᶠ n in atTop, ⌊(weightedData q a (primeData q a) w n / oneCopy q w).re+1/2⌋₊ =
      analyticOrderNatAt riemannZeta (1/2+w*Complex.I) := by
  have he := order_exact rh hq ha w
  simp only [measuredOrder,singleAtom,critical_im] at he
  exact he

example (rh : RiemannHypothesis) (hq : 1 < q) (ha : 0 < a) (w E : ℝ)
    (he : E < ‖oneCopy q w‖/2) (hu : ∀ᶠ n : ℕ in atTop,
      ((n^2:ℕ):ℝ)⁻¹ * ∑ j ∈ Finset.range (n^2),
        (let t := (n:ℝ)+n*((j:ℝ)/((n^2:ℕ):ℝ))
         let k := ⌊exp (t/a)⌋₊
         √((k:ℝ)^a) * |U k - primeData q a k|) ≤ E) :
    ∀ᶠ n in atTop, measuredOrder q a U w n =
      analyticOrderNatAt riemannZeta (1/2+w*Complex.I) := by
  exact order_stable rh hq ha (w := w) (E := E)
    (by rw [singleAtom,critical_im]; exact he) hu

end
