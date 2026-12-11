module

public import PaperLib.NumberTheory.ClassFieldHecke.CyclotomicRiemannHypothesis
public import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# Cyclotomic factorization at a fixed level

Reindex the two Takagi–Artin products by Dirichlet characters. The product uses primitive
representatives. The zero criterion uses the original level and therefore requires positive
real part. Both statements exclude the pole.
-/

public section

open Complex NumberField TauCeti TauCeti.ClassFieldTheory TauCeti.LFunctions
open scoped NumberField

namespace MathPapers.AbelianERH

variable {q : ℕ} [NeZero q]

/-- Every complex character of the cyclotomic Galois group comes from exactly one
Dirichlet character at the given level. -/
theorem cyclotomicChar_bijective (F : Type) [Field F] [NumberField F]
    [IsCyclotomicExtension {q} ℚ F] :
    Function.Bijective (DirichletCharacter.toCyclotomicGaloisChar (q := q) F) := by
  refine ⟨DirichletCharacter.toCyclotomicGaloisChar_injective F, fun η ↦ ?_⟩
  let e := IsCyclotomicExtension.Rat.galEquivZMod q F
  refine ⟨MulChar.equivToUnitHom.symm (η.comp e.symm.toMonoidHom), ?_⟩
  refine MonoidHom.ext fun σ ↦ ?_
  rw [DirichletCharacter.toCyclotomicGaloisChar_apply, MulChar.toUnitHom_eq,
    Equiv.apply_symm_apply]
  exact congrArg η (e.symm_apply_apply σ)

/-- The primitive Dirichlet factor, including the conductor-one case. -/
@[expose] noncomputable def primitiveFactor (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  @DirichletCharacter.LFunction _ ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter

private theorem levelOne {n : ℕ} [NeZero n] (hn : n = 1) (χ : DirichletCharacter ℂ n) :
    χ.LFunction = riemannZeta := by
  subst n
  exact DirichletCharacter.LFunction_modOne_eq

/-- The factor indexed by the principal character is the full Riemann zeta function. -/
theorem primitiveFactor_one :
    primitiveFactor (1 : DirichletCharacter ℂ q) = riemannZeta := by
  let χ : DirichletCharacter ℂ q := 1
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact levelOne (n := χ.conductor) (DirichletCharacter.eq_one_iff_conductor_eq_one.mp
    (show χ = 1 from rfl)) χ.primitiveCharacter

/-- Removing the imprimitive Euler factors preserves zeros on the punctured right half-plane. -/
theorem primitiveFactor_eq_zero_iff (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    primitiveFactor χ s = 0 ↔ χ.LFunction s = 0 :=
  (DirichletCharacter.LFunction_primitiveCharacter_eq_zero_iff χ hs (.inr hs1)).symm

/-- The positive-real-part restriction is sharp. For every higher level the principal
character has an extra zero at the origin, while its primitive factor has value −1/2. -/
theorem principal_zero_at_origin (hq : 1 < q) :
    (1 : DirichletCharacter ℂ q).LFunction 0 = 0 ∧
      primitiveFactor (1 : DirichletCharacter ℂ q) 0 = -1 / 2 := by
  rw [primitiveFactor_one]
  refine ⟨?_, riemannZeta_zero⟩
  change DirichletCharacter.LFunctionTrivChar q 0 = 0
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta zero_ne_one]
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hq
  rw [Finset.prod_eq_zero hp (by simp), zero_mul]

section Cyclotomic

variable (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {q} ℚ F]

private theorem artinFactor_eq [IsAbelianGalois ℚ F] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s ≠ 1) :
    heckeLFunctionC (primitiveArtinCharacter ℚ F (χ.toCyclotomicGaloisChar F)).character s =
      primitiveFactor χ s := by
  by_cases h : χ = 1
  · subst χ
    rw [DirichletCharacter.toCyclotomicGaloisChar_one, ← abelianHeckeL_def,
      abelianHeckeL_one, dedekindZetaC_rat_eq_riemannZeta hs, primitiveFactor_one]
  · exact DirichletCharacter.heckeLFunctionC_primitiveArtinCharacter_toCyclotomicGaloisChar_of_ne_one
      F h s

/-- Full cyclotomic product with one primitive factor for each character modulo `q`. -/
theorem cyclotomic_factorization {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC F s = ∏ᶠ χ : DirichletCharacter ℂ q, primitiveFactor χ s := by
  classical
  have : IsAbelianGalois ℚ F := IsCyclotomicExtension.isAbelianGalois {q} ℚ F
  rw [heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.2.2.2.2.1 ℚ F hs,
    ← finprod_eq_prod_of_fintype,
    ← finprod_comp _ (cyclotomicChar_bijective (q := q) F)]
  exact finprod_congr fun χ ↦ artinFactor_eq F χ hs

/-- For an intermediate field keep precisely the characters trivial on its fixing subgroup. -/
theorem intermediate_factorization (E : IntermediateField ℚ F) {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC E s = ∏ᶠ χ : {χ : DirichletCharacter ℂ q //
      E.fixingSubgroup ≤ (χ.toCyclotomicGaloisChar F).ker}, primitiveFactor χ.val s := by
  classical
  have : IsAbelianGalois ℚ F := IsCyclotomicExtension.isAbelianGalois {q} ℚ F
  let e := Equiv.ofBijective _ (cyclotomicChar_bijective (q := q) F)
  let eE := e.subtypeEquivOfSubtype (p := fun η ↦ E.fixingSubgroup ≤ η.ker)
  rw [heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.2.2.2.2.2.1 ℚ F E hs,
    ← finprod_comp_equiv eE]
  exact finprod_congr fun χ ↦ artinFactor_eq F χ.val hs

private theorem factorProduct_zero_iff {ι : Type} [Finite ι] (f : ι → DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    (∏ᶠ i, primitiveFactor (f i) s) = 0 ↔ ∃ i, (f i).LFunction s = 0 := by
  classical
  let _ := Fintype.ofFinite ι
  simp only [finprod_eq_prod_of_fintype, Finset.prod_eq_zero_iff, Finset.mem_univ,
    true_and, primitiveFactor_eq_zero_iff _ hs hs1]

/-- Exact zero-set equality at the original level, without GRH. -/
theorem cyclotomic_zero_iff {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    dedekindZetaC F s = 0 ↔ ∃ χ : DirichletCharacter ℂ q, χ.LFunction s = 0 := by
  rw [cyclotomic_factorization (q := q) F hs1]
  exact factorProduct_zero_iff (fun χ : DirichletCharacter ℂ q ↦ χ) hs hs1

/-- A zero downstairs is witnessed by a character trivial on the fixing subgroup. -/
theorem intermediate_zero_iff (E : IntermediateField ℚ F) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    dedekindZetaC E s = 0 ↔ ∃ χ : DirichletCharacter ℂ q,
      E.fixingSubgroup ≤ (χ.toCyclotomicGaloisChar F).ker ∧ χ.LFunction s = 0 := by
  rw [intermediate_factorization (q := q) F E hs1, factorProduct_zero_iff _ hs hs1]
  exact ⟨fun ⟨χ, hz⟩ ↦ ⟨χ.val, χ.property, hz⟩, fun ⟨χ, hχ, hz⟩ ↦ ⟨⟨χ, hχ⟩, hz⟩⟩

/-- The fixed-level equivalence, including levels one and two. -/
theorem cyclotomic_rh_iff :
    NumberField.RiemannHypothesis F ↔
      ∀ χ : DirichletCharacter ℂ q, χ.RiemannHypothesis := by
  refine ⟨fun h χ ↦ h.dirichletCharacter_riemannHypothesis_of_isCyclotomicExtension χ,
    fun h s hs0 hs1 hz ↦ ?_⟩
  obtain ⟨χ, hχ⟩ := (cyclotomic_zero_iff (q := q) F hs0 (fun e ↦ by simp [e] at hs1)).mp hz
  exact h χ s hs0 hs1 hχ

/-- The exact character family needed for RH of a given intermediate field. -/
theorem intermediate_rh_iff (E : IntermediateField ℚ F) :
    NumberField.RiemannHypothesis E ↔ ∀ χ : DirichletCharacter ℂ q,
      E.fixingSubgroup ≤ (χ.toCyclotomicGaloisChar F).ker → χ.RiemannHypothesis := by
  constructor
  · intro h χ hχ s hs0 hs1 hz
    exact h s hs0 hs1 ((intermediate_zero_iff (q := q) F E hs0 (fun e ↦ by simp [e] at hs1)).mpr
      ⟨χ, hχ, hz⟩)
  · intro h s hs0 hs1 hz
    obtain ⟨χ, hχ, hL⟩ := (intermediate_zero_iff (q := q) F E hs0
      (fun e ↦ by simp [e] at hs1)).mp hz
    exact h χ hχ s hs0 hs1 hL

end Cyclotomic

end MathPapers.AbelianERH
