module

public import LindelofHypothesis.AveragedCriterion
public import LindelofHypothesis.RationalComparison
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Statement
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Proof

/-! # Excluding simultaneous excess on regular rational bands -/

@[expose] public section
open Real Set Filter Metric Finset
open scoped Topology ComplexConjugate
namespace MathPapers.LindelofHypothesis
noncomputable section

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
variable {ι : Type*} [Fintype ι] (D : DilationMix ι)

theorem smoothed_of_averaged_excess {q b m : ℕ} {H : Primes.Band}
    (h : AveragedExcess D q b m H) : Smoothed b m q H 1 primeLogWeight := by
  obtain ⟨W,hw,ht⟩ := h
  have hm := logWindow_mix D hw
  refine ⟨mixWindow D W,hm.nonneg,hm.lip,hm.periodize,fun s hs => ?_⟩
  rw [Nat.cast_one,div_one]
  exact ht s hs

/-- Uniform in the averaging measure. Along the geometric sequence
of integer scales, rounding an excess would produce a forbidden band. -/
theorem geometric_no_excess {q : ℕ} (hp : q.Prime) (hq : 1000000 ≤ q)
    (P : ScaleParams) :
    ∀ᶠ u : ℕ in atTop, let b := q^u
    ∀ H, RegularH b (b^P.J) P.c H → ¬ Smoothed b (b^P.J) q H 1 primeLogWeight := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt hp.one_lt
  filter_upwards [ht.eventually (eventually_ge_atTop 2),
    ht.eventually (rational_bands_at_scale hp hq P),
    ht.eventually (round_statement q P.J hp.one_lt P.J_large)] with u hb he hr
  intro b H hH h
  obtain ⟨L,core,hl,hx⟩ := hr H 1 primeLogWeight hH.subset
    (fun p => (primeLogWeight_pos p).le) primeLogWeight_le h
  let s : Scale q P :=
    ⟨q^u,(q^u)^P.J,u*P.J,hb,rfl,(pow_mul _ _ _).symm,L,core,H,hl,hH⟩
  exact he s rfl hx

theorem averaged_prime_test {q : ℕ} (hp : q.Prime) (hq : 1000000 ≤ q) :
    AveragedPrimeTest D q := by
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop 100000] with J hJ k hk
  let P : ScaleParams := ⟨J,hJ,k,hk⟩
  apply (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt).frequently
  apply Eventually.frequently
  filter_upwards [geometric_no_excess hp hq P] with u hu H hH he
  exact hu H hH (smoothed_of_averaged_excess D he)

end
end MathPapers.LindelofHypothesis
