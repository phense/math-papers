module

public import LindelofHypothesis.ArithmeticAverage

/-! # Lindelöf from a two-point average of rational prime sums -/

@[expose] public section
open Real Set Filter Metric Finset
open scoped Topology ComplexConjugate
namespace MathPapers.LindelofHypothesis
noncomputable section

/-- The multiplier vanishes at 3/4 + (2k+1)i for every integer k.
The proof uses OpenAI's arithmetic comparison, rounding theorem and
Gaussian explicit formula. See vendor/openai-math/NOTICE.md. -/
theorem lindelof : _root_.LindelofHypothesis := by
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes 1000000
  let w := Real.exp (π/4)
  let D : DilationMix Bool :=
    { shift := fun j => if j then π else 0
      weight := fun j => if j then 1/(w+1) else w/(w+1)
      nonneg := by
        intro j
        unfold w
        split <;> positivity
      total := by
        rw [Fintype.sum_bool]
        simp only [ite_true, Bool.false_eq_true, ite_false, ← add_div]
        rw [add_comm 1 w, div_self (by unfold w; positivity)] }
  exact lh_of_averaged_prime_test D hp.one_lt (averaged_prime_test D hp hq)

end
end MathPapers.LindelofHypothesis
