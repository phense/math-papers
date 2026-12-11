module

public import PaperLib.NumberTheory.ClassFieldHecke.CyclotomicRiemannHypothesis
public import Mathlib.Analysis.Analytic.Order

/-!
# Descent along an abelian extension of number fields

Separating the trivial Artin character gives an entire cofactor. This proves monotonicity
of zero multiplicities away from the pole, even when the base is not abelian over ℚ.
-/

public section

open Complex Filter Topology NumberField TauCeti TauCeti.ClassFieldTheory
open TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped NumberField

namespace MathPapers.AbelianERH

section Relative

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsAbelianGalois K L]

/-- An entire witness for divisibility, without dividing by the possibly vanishing base zeta. -/
theorem exists_entire_cofactor :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g Set.univ ∧
      ∀ s : ℂ, s ≠ 1 → dedekindZetaC L s = dedekindZetaC K s * g s := by
  classical
  let g : ℂ → ℂ := fun s ↦ ∏ η ∈ Finset.univ.erase (1 : Gal(L/K) →* ℂˣ),
    heckeLFunctionC (primitiveArtinCharacter K L η).character s
  refine ⟨g, ?_, ?_⟩
  · refine Finset.analyticOnNhd_fun_prod _ fun η hη ↦ ?_
    have hne : (primitiveArtinCharacter K L η).character ≠ 1 := by
      intro h1
      apply (Finset.mem_erase.mp hη).1
      apply primitiveArtinCharacter_injective
      rw [primitiveArtinCharacter_one]
      exact PrimitiveRayClassCharacter.character_eq_one_iff.mp h1
    have hd : Differentiable ℂ (heckeLFunctionC (primitiveArtinCharacter K L η).character) :=
      heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.2.2.1 hne
    exact hd.differentiableOn.analyticOnNhd isOpen_univ
  · intro s hs
    rw [heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.2.2.2.2.1 K L hs,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : Gal(L/K) →* ℂˣ)),
      ← abelianHeckeL_def, abelianHeckeL_one]

/-- In a finite abelian extension the order of vanishing cannot decrease away from one. -/
theorem analyticOrderAt_dedekindZetaC_le {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt (dedekindZetaC K) s ≤ analyticOrderAt (dedekindZetaC L) s := by
  obtain ⟨g, hg, h⟩ := exists_entire_cofactor K L
  have hK : AnalyticAt ℂ (dedekindZetaC K) s :=
    heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.1 K s hs
  have he : dedekindZetaC L =ᶠ[𝓝 s] (dedekindZetaC K * g) := by
    filter_upwards [eventually_ne_nhds hs] with z hz using h z hz
  rw [analyticOrderAt_congr he, analyticOrderAt_mul hK (hg s (Set.mem_univ s))]
  exact le_self_add

/-- Dedekind RH descends from the top of an abelian extension. -/
theorem rh_of_abelian_extension (h : NumberField.RiemannHypothesis L) :
    NumberField.RiemannHypothesis K := by
  obtain ⟨g, _, hfactor⟩ := exists_entire_cofactor K L
  intro s hs0 hs1 hz
  apply h s hs0 hs1
  rw [hfactor s (fun e ↦ by simp [e] at hs1), hz, zero_mul]

end Relative

/-- An embedding suffices. Use it as the algebra structure instead of changing the model of K. -/
theorem rh_of_embedding {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [IsAbelianGalois ℚ L] (ι : K →ₐ[ℚ] L) (h : NumberField.RiemannHypothesis L) :
    NumberField.RiemannHypothesis K := by
  let _ := ι.toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  have := IsAbelianGalois.tower_top ℚ K L
  exact rh_of_abelian_extension K L h

end MathPapers.AbelianERH
