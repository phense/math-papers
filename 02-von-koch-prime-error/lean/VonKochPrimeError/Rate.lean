module

public import LindelofHypothesis.AveragedCriterion
public import PaperLib.NumberTheory.RiemannHypothesis.Quasi

/-!
# An individual exponent in the averaged prime test

The smallest prime admitted by the cutoff and the dilation band has
logarithm at least (2J + 100 - 1 - 1/2) log b. We measure the allowed
excess at this edge. No arithmetic comparison theorem is imported.
-/

@[expose] public section
open Real Filter Finset
open MathPapers.LindelofHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace MathPapers.VonKochPrimeError
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Exponent of the lower edge of the prime range. -/
def edge (J : ℕ) : ℝ := 2 * J + 197 / 2

lemma edge_pos (J : ℕ) : 0 < edge J := by unfold edge; positivity

theorem log_scale (b J : ℕ) :
    log (Xval b (b ^ J)) = (edge J + 3/2) * log b := by
  simp only [edge, Xval, Nat.cast_pow, ← pow_mul, ← pow_add, log_pow]
  push_cast
  ring

/-- All dilations in the band share the same window and cutoff. -/
def ExcessAt (D : DilationMix ι) (q J b : ℕ) (β : ℝ) (H : Band) : Prop :=
  ∃ W, LogWindow (log q) W ∧ ∀ s ∈ H.carrier,
    log q + 2 * exp ((β-1) * edge J * log b) ≤
      primeSample (mixWindow D W) (log (Xval b (b^J))) (log s) (log b / 2)

/-- The successful scales can be sparse and depend on the regularity constant. -/
def PassesRate (D : DilationMix ι) (q J : ℕ) (β : ℝ) : Prop :=
  ∀ k : ℝ, 0 < k → ∃ᶠ b : ℕ in atTop,
    ∀ H, RegularH b (b^J) k H → ¬ ExcessAt D q J b β H

/-- An eventual version for the converse. -/
def EventuallyPassesRate (D : DilationMix ι) (q J : ℕ) (β : ℝ) : Prop :=
  ∀ k : ℝ, 0 < k → ∀ᶠ b : ℕ in atTop,
    ∀ H, RegularH b (b^J) k H → ¬ ExcessAt D q J b β H

/-- The arithmetic comparison uses a margin of 2b/m. -/
def comparisonExponent (J : ℕ) : ℝ := 1 - (J - 1 : ℝ) / edge J

theorem comparison_margin {b : ℕ} (hb : 0 < b) (J : ℕ) :
    exp ((comparisonExponent J - 1) * edge J * log b) = (b:ℝ) / (b^J : ℕ) := by
  have hp : (0 : ℝ) < b := by exact_mod_cast hb
  have he := edge_pos J
  rw [comparisonExponent, show (1 - (J - 1 : ℝ) / edge J - 1) * edge J * log b =
    log b - (J:ℝ) * log b by field_simp; ring, exp_sub, exp_nat_mul, exp_log hp, Nat.cast_pow]

theorem comparison_excess {b : ℕ} (hb : 0 < b) (D : DilationMix ι) (q J : ℕ) (H : Band) :
    ExcessAt D q J b (comparisonExponent J) H ↔ AveragedExcess D q b (b^J) H := by
  unfold ExcessAt AveragedExcess
  rw [comparison_margin hb]

theorem comparison_exponent_range {J : ℕ} (hJ : 1 < J) :
    1/2 < comparisonExponent J ∧ comparisonExponent J < 1 := by
  have hj : (1 : ℝ) < J := by exact_mod_cast hJ
  have he := edge_pos J
  unfold comparisonExponent
  constructor
  · have h : (J - 1 : ℝ) / edge J < 1/2 := by
      rw [div_lt_iff₀ he]; unfold edge; linarith
    linarith
  · exact sub_lt_self _ (div_pos (by linarith) he)

end
end MathPapers.VonKochPrimeError
