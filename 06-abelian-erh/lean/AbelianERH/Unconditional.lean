module

public import AbelianERH.Core
public import PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis

/-!
# Corollaries using PaperLib's Dirichlet GRH pillar

These statements have no GRH argument. Their proofs depend on the additional axiom
behind `PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero`.
-/

public section

open NumberField TauCeti.LFunctions

namespace MathPapers.AbelianERH.Unconditional

/-- Dedekind RH for each cyclotomic field. -/
theorem cyclotomic_rh (q : ℕ) [NeZero q] :
    NumberField.RiemannHypothesis (CyclotomicField q ℚ) :=
  cyclotomic_rh_of_grh PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero q

variable (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K]

/-- Dedekind RH for every finite abelian extension of the rationals. -/
theorem abelian_rh : NumberField.RiemannHypothesis K :=
  abelian_rh_of_grh PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero K

/-- The continued zeta function is nonzero to the right of the line away from one. -/
theorem dedekindZetaC_ne_zero {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    dedekindZetaC K s ≠ 0 :=
  (abelian_rh K).dedekindZetaC_ne_zero_of_half_lt_re hs hs1

/-- The entire xi function is nonzero off the critical line. -/
theorem dedekindXi_ne_zero {s : ℂ} (hs : s.re ≠ 1 / 2) : dedekindXi K s ≠ 0 :=
  (abelian_rh K).dedekindXi_ne_zero_of_ne_half hs

end MathPapers.AbelianERH.Unconditional
