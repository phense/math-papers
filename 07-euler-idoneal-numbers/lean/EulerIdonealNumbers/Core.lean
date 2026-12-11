import EulerIdonealNumbers.Forms
import EulerIdonealNumbers.Triples
import EulerIdonealNumbers.Analytic
import EulerIdonealNumbers.Sieve

/-!
# Completeness under Dirichlet GRH

The analytic estimate applies from 34⁴ onwards.
The two finite searches and the periodic sieve are checked by the Lean kernel.
-/

namespace MathPapers.EulerIdonealNumbers

theorem classification_of_grh (h : GeneralizedRiemannHypothesis) (n : ℕ) :
    Idoneal n ↔ n ∈ euler := by
  by_cases hn : n < 34 ^ 4
  · exact classification_below hn
  exact ⟨fun hi ↦ (not_idoneal_of_ge_fourth_power h (le_of_not_gt hn) hi).elim, idoneal_of_mem⟩

theorem triples_iff_of_grh (h : GeneralizedRiemannHypothesis) (n : ℕ) :
    _root_.Idoneal.IsIdoneal n ↔ Idoneal n :=
  ⟨of_triples, fun hi ↦ triples_of_mem ((classification_of_grh h n).mp hi)⟩

theorem triples_classification_of_grh (h : GeneralizedRiemannHypothesis) (n : ℕ) :
    _root_.Idoneal.IsIdoneal n ↔ n ∈ _root_.Idoneal.knownIdonealNumbers := by
  rw [triples_iff_of_grh h, classification_of_grh h, ← euler_eq_known, List.mem_toFinset]

theorem completeness_of_grh (h : GeneralizedRiemannHypothesis) :
    _root_.Idoneal.IdonealCompletenessStatement :=
  fun n ↦ (triples_classification_of_grh h n).mp

open Finset in
/-- At the rounded scale t = 6, positivity already fails beyond Euler's list.
The form [37,24,67] witnesses the failure of idoneality at the next prime. -/
theorem rounding_example :
    Nat.sqrt (Nat.sqrt 2335) = 6 ∧ splitWeight 2335 36 = 0 ∧
    Witness 2335 37 12 67 := by
  classical
  refine ⟨by decide +kernel, ?_, by unfold Witness; decide⟩
  have check : ∀ p ∈ range 36, p.Prime → ¬ p ∣ 2 * 2335 →
      ∀ b ∈ range p, ¬ p ∣ 2335 + b * b := by decide +kernel
  unfold splitWeight
  apply sum_eq_zero
  intro p hp
  split
  next h =>
    obtain ⟨r, hr⟩ := h.2.2
    have : Fact p.Prime := ⟨h.1⟩
    exfalso
    apply check p hp h.1 h.2.1 r.val (mem_range.mpr r.val_lt)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ← hr]
    exact add_neg_cancel _
  next => rfl

open TauCeti TauCeti.GlobalNumberFields

local instance (n : ℕ) [NeZero n] : Fact (¬ IsSquare (-(n : ℚ))) :=
  ⟨not_isSquare_of_neg (neg_lt_zero.mpr (Nat.cast_pos.mpr (NeZero.pos n)))⟩

/-- All classes in the order of discriminant -4n have square one precisely on Euler's list. -/
theorem pic_iff_of_grh (h : GeneralizedRiemannHypothesis) (n : ℕ) [NeZero n] :
    (∀ x : Pic (QuadraticOrder.numberFieldOrder (-(↑(4 * n : ℕ) : ℤ))
      (Or.inl (by omega))), x ^ 2 = 1) ↔ n ∈ euler :=
  (idoneal_iff_pic n).symm.trans (classification_of_grh h n)

end MathPapers.EulerIdonealNumbers
