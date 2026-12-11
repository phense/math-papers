module

public import AbelianERH.Factorization
public import AbelianERH.Descent

/-!
# Dirichlet GRH is equivalent to abelian ERH

At level q one needs precisely the fields whose finite conductor divides q. Globally,
Kronecker–Weber provides a cyclotomic overfield for each abelian number field. All results
here leave the analytic hypothesis explicit or state an equivalence.
-/

public section

open NumberField TauCeti.LFunctions TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

namespace MathPapers.AbelianERH

/-- Dedekind RH restricted to finite abelian extensions of the rationals. -/
@[expose]
def AbelianRiemannHypothesis : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K], NumberField.RiemannHypothesis K

/-- Fixed-level equivalence on the canonical cyclotomic model. -/
theorem cyclotomicField_rh_iff (q : ℕ) [NeZero q] :
    NumberField.RiemannHypothesis (CyclotomicField q ℚ) ↔
      ∀ χ : DirichletCharacter ℂ q, χ.RiemannHypothesis := by
  have : IsCyclotomicExtension {q} ℚ (CyclotomicField q ℚ) :=
    CyclotomicField.isCyclotomicExtension q ℚ
  exact cyclotomic_rh_iff (q := q) _

/-- Dirichlet GRH implies RH for each cyclotomic field. -/
theorem cyclotomic_rh_of_grh (h : GeneralizedRiemannHypothesis) (q : ℕ) [NeZero q] :
    NumberField.RiemannHypothesis (CyclotomicField q ℚ) :=
  (cyclotomicField_rh_iff q).mpr (h q)

/-- Testing all cyclotomic fields is equivalent to Dirichlet GRH. -/
theorem grh_iff_cyclotomic_rh :
    GeneralizedRiemannHypothesis ↔
      ∀ (q : ℕ) [NeZero q], NumberField.RiemannHypothesis (CyclotomicField q ℚ) :=
  ⟨cyclotomic_rh_of_grh, fun h q _ ↦ (cyclotomicField_rh_iff q).mp (h q)⟩

private theorem cyclotomic_abelian (q : ℕ) [NeZero q] :
    IsAbelianGalois ℚ (CyclotomicField q ℚ) := by
  have : IsCyclotomicExtension {q} ℚ (CyclotomicField q ℚ) :=
    CyclotomicField.isCyclotomicExtension q ℚ
  exact IsCyclotomicExtension.isAbelianGalois {q} ℚ _

/-- One modulus suffices for every abelian field whose finite conductor divides it. -/
theorem rh_of_conductor_dvd (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K]
    {q : ℕ} [NeZero q] (hd : Ideal.absNorm (abelianConductor ℚ K).finitePart ∣ q)
    (h : ∀ χ : DirichletCharacter ℂ q, χ.RiemannHypothesis) :
    NumberField.RiemannHypothesis K := by
  obtain ⟨ι⟩ := (nonempty_algHom_cyclotomicField_iff K q).mpr hd
  have := cyclotomic_abelian q
  exact rh_of_embedding ι ((cyclotomicField_rh_iff q).mpr h)

/-- The conductor-bounded family has exactly the strength of the characters at level q. -/
theorem level_rh_iff_conductor_dvd (q : ℕ) [NeZero q] :
    (∀ χ : DirichletCharacter ℂ q, χ.RiemannHypothesis) ↔
      ∀ (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K],
        Ideal.absNorm (abelianConductor ℚ K).finitePart ∣ q → NumberField.RiemannHypothesis K := by
  refine ⟨fun h K _ _ _ hd ↦ rh_of_conductor_dvd K hd h, fun h ↦ ?_⟩
  have := cyclotomic_abelian q
  apply (cyclotomicField_rh_iff q).mp
  apply h
  exact (nonempty_algHom_cyclotomicField_iff _ q).mp ⟨AlgHom.id ℚ _⟩

/-- Kronecker–Weber and abelian descent give Dedekind RH for any abelian number field. -/
theorem abelian_rh_of_grh (h : GeneralizedRiemannHypothesis)
    (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K] :
    NumberField.RiemannHypothesis K := by
  obtain ⟨q, hq, ⟨ι⟩⟩ := kroneckerWeber K
  have : NeZero q := ⟨hq⟩
  have := cyclotomic_abelian q
  exact rh_of_embedding ι (cyclotomic_rh_of_grh h q)

/-- Dirichlet GRH and the abelian part of the extended Riemann hypothesis are equivalent. -/
theorem grh_iff_abelian_rh : GeneralizedRiemannHypothesis ↔ AbelianRiemannHypothesis := by
  refine ⟨abelian_rh_of_grh, fun h ↦ grh_iff_cyclotomic_rh.mpr ?_⟩
  intro q hq
  have := cyclotomic_abelian q
  exact h (CyclotomicField q ℚ)

/-- Zero-free region for the continued Dedekind zeta function with its pole excluded. -/
theorem dedekindZetaC_ne_zero_of_grh (h : GeneralizedRiemannHypothesis)
    (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K] {s : ℂ}
    (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : dedekindZetaC K s ≠ 0 :=
  (abelian_rh_of_grh h K).dedekindZetaC_ne_zero_of_half_lt_re hs hs1

/-- The entire xi function needs no exception at one. -/
theorem dedekindXi_ne_zero_of_grh (h : GeneralizedRiemannHypothesis)
    (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K] {s : ℂ}
    (hs : s.re ≠ 1 / 2) : dedekindXi K s ≠ 0 :=
  (abelian_rh_of_grh h K).dedekindXi_ne_zero_of_ne_half hs

end MathPapers.AbelianERH
