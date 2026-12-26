module

public import MersennePrimes.RadicalPair
import Mathlib.Tactic

/-! Enlarge the cyclotomic modulus and recover generation over its cyclotomic subfield. -/

public section
noncomputable section
namespace MersennePrimes
open NumberField Polynomial

theorem radicalPair_enlarge {n r N : ℕ} {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsCyclotomicExtension {N} K L]
    (hN : 0 < N) (hd : n ∣ N) (h : radicalPair n r K) : radicalPair N r L := by
  let _ : NeZero N := ⟨hN.ne'⟩
  let ξ := IsCyclotomicExtension.zeta N K L
  have hξ : IsPrimitiveRoot ξ N := IsCyclotomicExtension.zeta_spec N K L
  obtain ⟨ζ,α,hz,ha,ht⟩ := h
  let i := algebraMap K L
  refine ⟨ξ,i α,hξ,?_,?_⟩
  · rw [← map_pow,ha]
    simp [← one_add_one_eq_two]
  · have he : Algebra.adjoin K ({ξ} : Set L) = ⊤ :=
      IsCyclotomicExtension.adjoin_primitive_root_eq_top hξ
    have hc := Algebra.adjoin_eq_adjoin_union ℚ {ζ,α} ({ξ} : Set L) ht
    rw [he,Subalgebra.restrictScalars_top] at hc
    rw [eq_top_iff,hc]
    apply Algebra.adjoin_le
    have h₁ : ξ ∈ Algebra.adjoin ℚ ({ξ,i α} : Set L) :=
      Algebra.subset_adjoin (by simp)
    have h₂ : i α ∈ Algebra.adjoin ℚ ({ξ,i α} : Set L) :=
      Algebra.subset_adjoin (by simp)
    have hz' : (i ζ)^N = 1 := by rw [← map_pow,(hz.pow_eq_one_iff_dvd N).mpr hd,map_one]
    obtain ⟨a,_,heq⟩ := hξ.eq_pow_of_pow_eq_one hz'
    have h₃ : i ζ ∈ Algebra.adjoin ℚ ({ξ,i α} : Set L) := by
      rw [← heq]
      exact pow_mem h₁ _
    intro x hx
    rcases hx with ⟨y,hy,rfl⟩ | hx
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact h₃
      · exact h₂
    · rwa [Set.mem_singleton_iff.mp hx]

theorem radicalPair_over {n r : ℕ} {E K : Type*} [Field E] [NumberField E] [Field K]
    [NumberField K] [Algebra E K] [IsCyclotomicExtension {n} ℚ E] (hn : 0 < n)
    (h : radicalPair n r K) :
    ∃ a : K, a^r = 2 ∧ Algebra.adjoin E ({a} : Set K) = ⊤ := by
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ,α,hz,ha,ht⟩ := h
  have hξ := (IsCyclotomicExtension.zeta_spec n ℚ E).map_of_injective
    (algebraMap E K).injective
  obtain ⟨a,_,he⟩ := hξ.eq_pow_of_pow_eq_one hz.pow_eq_one
  refine ⟨α,ha,?_⟩
  apply Subalgebra.restrictScalars_injective ℚ
  rw [Subalgebra.restrictScalars_top,eq_top_iff,← ht]
  apply Algebra.adjoin_le
  intro x hx
  change x ∈ Algebra.adjoin E ({α} : Set K)
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · rw [← he]
    exact pow_mem (Subalgebra.algebraMap_mem (Algebra.adjoin E {α}) _) _
  · rw [Set.mem_singleton_iff.mp hx]
    exact Algebra.subset_adjoin (Set.mem_singleton α)

end MersennePrimes
