import EulerIdonealNumbers.Forms
import EulerIdonealNumbers.Triples
import EulerIdonealNumbers.Split
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Weinberger.Large

/-!
# Completeness under Dirichlet GRH

The analytic input is the split-prime theorem from Weinberger.Large.
The two finite searches and the periodic sieve are checked by the Lean kernel.
-/

namespace MathPapers.EulerIdonealNumbers

theorem nonvanishing_of_grh (h : GeneralizedRiemannHypothesis) :
    Erdos985.DirichletLNonvanishingRightOfHalf := by
  intro N _ χ s hs hχ
  rcases hχ with hχ | hs'
  · exact h.LFunction_ne_zero_of_half_lt_re_of_ne_one hχ hs
  · exact h.LFunction_ne_zero_of_half_lt_re χ hs hs'

theorem not_idoneal_of_large (h : GeneralizedRiemannHypothesis) {n : ℕ} (hn : 10 ^ 8 ≤ n) :
    ¬ Idoneal n := by
  obtain ⟨p, hp, hp2, hpn, hlt, hsq⟩ :=
    Weinberger.exists_split_prime_of_GRH (nonvanishing_of_grh h) hn
  have hc : p.Coprime (4 * n) :=
    ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_right 2 |>.mul_right
      (hp.coprime_iff_not_dvd.mpr hpn)
  exact fun hi ↦ hi.nonsquare hp (hp.coprime_iff_not_dvd.mp hc) hlt.le hsq

theorem classification_of_grh (h : GeneralizedRiemannHypothesis) (n : ℕ) :
    Idoneal n ↔ n ∈ euler := by
  by_cases hn : n < 10 ^ 8
  · exact classification hn
  exact ⟨fun hi ↦ (not_idoneal_of_large h (le_of_not_gt hn) hi).elim, idoneal_of_mem⟩

theorem triples_iff_of_grh (h : GeneralizedRiemannHypothesis) (n : ℕ) :
    _root_.Idoneal.IsIdoneal n ↔ Idoneal n :=
  ⟨of_triples, fun hi ↦ triples_of_mem ((classification_of_grh h n).mp hi)⟩

theorem triples_classification_of_grh (h : GeneralizedRiemannHypothesis) (n : ℕ) :
    _root_.Idoneal.IsIdoneal n ↔ n ∈ _root_.Idoneal.knownIdonealNumbers := by
  rw [triples_iff_of_grh h, classification_of_grh h, ← euler_eq_known, List.mem_toFinset]

theorem completeness_of_grh (h : GeneralizedRiemannHypothesis) :
    _root_.Idoneal.IdonealCompletenessStatement :=
  fun n ↦ (triples_classification_of_grh h n).mp

open TauCeti TauCeti.GlobalNumberFields

local instance (n : ℕ) [NeZero n] : Fact (¬ IsSquare (-(n : ℚ))) :=
  ⟨not_isSquare_of_neg (neg_lt_zero.mpr (Nat.cast_pos.mpr (NeZero.pos n)))⟩

/-- All classes in the order of discriminant -4n have square one precisely on Euler's list. -/
theorem pic_iff_of_grh (h : GeneralizedRiemannHypothesis) (n : ℕ) [NeZero n] :
    (∀ x : Pic (QuadraticOrder.numberFieldOrder (-(↑(4 * n : ℕ) : ℤ))
      (Or.inl (by omega))), x ^ 2 = 1) ↔ n ∈ euler :=
  (idoneal_iff_pic n).symm.trans (classification_of_grh h n)

end MathPapers.EulerIdonealNumbers
