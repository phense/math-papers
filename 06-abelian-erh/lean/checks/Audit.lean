import AbelianERH

/-!
Run with `lake env lean checks/Audit.lean` after building the library.
Check every public declaration in the four modules, then exercise the small levels
and the normalization at the pole.
-/

open MathPapers.AbelianERH NumberField TauCeti.LFunctions

-- Factorization
#print axioms MathPapers.AbelianERH.cyclotomicChar_bijective
#print axioms MathPapers.AbelianERH.primitiveFactor
#print axioms MathPapers.AbelianERH.primitiveFactor_one
#print axioms MathPapers.AbelianERH.primitiveFactor_eq_zero_iff
#print axioms MathPapers.AbelianERH.principal_zero_at_origin
#print axioms MathPapers.AbelianERH.cyclotomic_factorization
#print axioms MathPapers.AbelianERH.intermediate_factorization
#print axioms MathPapers.AbelianERH.cyclotomic_zero_iff
#print axioms MathPapers.AbelianERH.intermediate_zero_iff
#print axioms MathPapers.AbelianERH.cyclotomic_rh_iff
#print axioms MathPapers.AbelianERH.intermediate_rh_iff

-- Descent
#print axioms MathPapers.AbelianERH.exists_entire_cofactor
#print axioms MathPapers.AbelianERH.analyticOrderAt_dedekindZetaC_le
#print axioms MathPapers.AbelianERH.rh_of_abelian_extension
#print axioms MathPapers.AbelianERH.rh_of_embedding

-- Core
#print axioms MathPapers.AbelianERH.AbelianRiemannHypothesis
#print axioms MathPapers.AbelianERH.cyclotomicField_rh_iff
#print axioms MathPapers.AbelianERH.cyclotomic_rh_of_grh
#print axioms MathPapers.AbelianERH.grh_iff_cyclotomic_rh
#print axioms MathPapers.AbelianERH.rh_of_conductor_dvd
#print axioms MathPapers.AbelianERH.level_rh_iff_conductor_dvd
#print axioms MathPapers.AbelianERH.abelian_rh_of_grh
#print axioms MathPapers.AbelianERH.grh_iff_abelian_rh
#print axioms MathPapers.AbelianERH.dedekindZetaC_ne_zero_of_grh
#print axioms MathPapers.AbelianERH.dedekindXi_ne_zero_of_grh

-- Unconditional
#print axioms PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero
#print axioms MathPapers.AbelianERH.Unconditional.cyclotomic_rh
#print axioms MathPapers.AbelianERH.Unconditional.abelian_rh
#print axioms MathPapers.AbelianERH.Unconditional.dedekindZetaC_ne_zero
#print axioms MathPapers.AbelianERH.Unconditional.dedekindXi_ne_zero

example : NumberField.RiemannHypothesis ℚ ↔
    ∀ χ : DirichletCharacter ℂ 1, χ.RiemannHypothesis :=
  NumberField.RiemannHypothesis.rat_iff_cyclotomicField_one.trans (cyclotomicField_rh_iff 1)

example : NumberField.RiemannHypothesis ℚ ↔
    ∀ χ : DirichletCharacter ℂ 2, χ.RiemannHypothesis :=
  NumberField.RiemannHypothesis.rat_iff_cyclotomicField_two.trans (cyclotomicField_rh_iff 2)

example (K : Type) [Field K] [NumberField K] :
    dedekindZetaC K 1 = 0 ∧ dedekindXi K 1 ≠ 0 :=
  ⟨dedekindZetaC_one_eq_zero K, dedekindXi_one_ne_zero (K := K)⟩

-- Specialize the global equivalence from outside its defining module.
example (h : GeneralizedRiemannHypothesis) (K : Type) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] : NumberField.RiemannHypothesis K :=
  (grh_iff_abelian_rh.mp h) K
