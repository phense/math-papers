import EulerIdonealNumbers.CentralList
import EulerIdonealNumbers.Core
import PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis

/-!
# Corollaries using PaperLib's Dirichlet GRH pillar
-/

namespace MathPapers.EulerIdonealNumbers.Unconditional

theorem sharp_bounds {n : ℕ} (hi : Idoneal n) : Central.Bounds n :=
  Central.sharp_bounds (Central.centralSign_of_grh
    PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero) hi

theorem central_completeness : _root_.Idoneal.IdonealCompletenessStatement :=
  Central.completeness (Central.centralSign_of_grh
    PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero)

theorem splitWeight_lower {n t : ℕ} (hn : 0 < n) (ht : 34 ≤ t) (hu : n < (t + 1) ^ 4) :
    (t : ℝ) ^ 2 / 256 ≤ splitWeight n (t * t) :=
  MathPapers.EulerIdonealNumbers.splitWeight_lower
    PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero hn ht hu

theorem exists_split {n : ℕ} (hn : 34 ^ 4 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 2 * n ∧ p * p < n ∧ IsSquare (-(n : ZMod p)) :=
  exists_split_of_grh PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero hn

theorem not_idoneal_of_ge_fourth_power {n : ℕ} (hn : 34 ^ 4 ≤ n) : ¬ Idoneal n :=
  MathPapers.EulerIdonealNumbers.not_idoneal_of_ge_fourth_power
    PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero hn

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
