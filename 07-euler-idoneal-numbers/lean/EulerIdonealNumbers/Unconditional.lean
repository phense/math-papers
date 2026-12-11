import EulerIdonealNumbers.Core
import PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis

/-!
# Corollaries using PaperLib's Dirichlet GRH pillar
-/

namespace MathPapers.EulerIdonealNumbers.Unconditional

theorem classification (n : ℕ) : Idoneal n ↔ n ∈ euler :=
  classification_of_grh PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero n

theorem triples_iff (n : ℕ) : _root_.Idoneal.IsIdoneal n ↔ Idoneal n :=
  triples_iff_of_grh PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero n

theorem triples_classification (n : ℕ) :
    _root_.Idoneal.IsIdoneal n ↔ n ∈ _root_.Idoneal.knownIdonealNumbers :=
  triples_classification_of_grh PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero n

theorem completeness : _root_.Idoneal.IdonealCompletenessStatement :=
  completeness_of_grh PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero

open TauCeti TauCeti.GlobalNumberFields

local instance (n : ℕ) [NeZero n] : Fact (¬ IsSquare (-(n : ℚ))) :=
  ⟨not_isSquare_of_neg (neg_lt_zero.mpr (Nat.cast_pos.mpr (NeZero.pos n)))⟩

theorem pic_iff (n : ℕ) [NeZero n] :
    (∀ x : Pic (QuadraticOrder.numberFieldOrder (-(↑(4 * n : ℕ) : ℤ))
      (Or.inl (by omega))), x ^ 2 = 1) ↔ n ∈ euler :=
  pic_iff_of_grh PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero n

end MathPapers.EulerIdonealNumbers.Unconditional
