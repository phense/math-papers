module

public import SignedAbelRemainder.Resonance
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Uniform density of the span of the orbit characters -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

open VonKochPrimeError.Single
open Complex (ZetaZeroIdx zetaZeroVal)
open scoped ComplexConjugate Pointwise

def tones : Submonoid C(K,ℂ) where
  carrier := {f | ∃ w, HasFrequency f w}
  one_mem' := ⟨0,fun _ ↦ by simp [phase]⟩
  mul_mem' := by
    rintro f g ⟨v,hv⟩ ⟨w,hw⟩
    exact ⟨v+w,hv.mul hw⟩

lemma tones_star : star (tones : Set C(K,ℂ)) ⊆ tones := by
  intro f hf
  obtain ⟨w,hw⟩ := Set.mem_star.mp hf
  refine ⟨-w,?_⟩
  simpa only [ContinuousMap.star_apply,Complex.star_def,starRingEnd_self_apply] using hw.conj

lemma tones_separate :
    (StarAlgebra.adjoin ℂ (tones : Set C(K,ℂ))).SeparatesPoints := by
  intro x y hxy
  have hn : ∃ p, coord p x ≠ coord p y := by
    by_contra! h
    exact hxy (Subtype.ext (funext fun p ↦ Subtype.ext (h p)))
  obtain ⟨p,hp⟩ := hn
  let f : C(K,ℂ) := ⟨coord p,coord_cont p⟩
  have hf : f ∈ tones := ⟨freq p,coord_frequency p⟩
  exact ⟨f,⟨f,StarAlgebra.subset_adjoin ℂ _ hf,rfl⟩,hp⟩

lemma tones_dense : Dense (Submodule.span ℂ (tones : Set C(K,ℂ)) : Set C(K,ℂ)) := by
  have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    _ tones_separate
  have hs : Submonoid.closure ((tones : Set C(K,ℂ)) ∪ star (tones : Set C(K,ℂ))) = tones :=
    le_antisymm (Submonoid.closure_le.mpr (union_subset Subset.rfl tones_star))
      (show (tones : Set C(K,ℂ)) ⊆ _ from
        subset_union_left.trans Submonoid.subset_closure)
  intro f
  rw [← hs]
  rw [← StarAlgebra.adjoin_eq_span]
  change f ∈ (StarAlgebra.adjoin ℂ (tones : Set C(K,ℂ))).topologicalClosure
  rw [h]
  exact ⟨⟩

end
end MathPapers.SignedAbel
