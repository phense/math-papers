module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic

/-! Bound the loss of degree of a radical of two over every abelian number field. -/

public section
noncomputable section
namespace MersennePrimes
open NumberField

open scoped IsMulCommutative ComplexConjugate

theorem abelianRadical_norm {E : Type*} [Field E] [NumberField E] [IsAbelianGalois ℚ E]
    {m d : ℕ} (hm : 0 < m) {y : E} (hy : y^m = 2^d) :
    ∃ r : ℚ, r^m = 2^(2*d) := by
  let φ : E →+* ℂ := Classical.choice inferInstance
  obtain ⟨τ,hτ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
    φ (ComplexEmbedding.conjugate φ) (Subsingleton.elim _ _)
  let c := τ.symm
  have hc : ComplexEmbedding.IsConj φ c := hτ.symm
  have hg (σ : Gal(E/ℚ)) : σ (y * c y) = y * c y := by
    have h₁ : ‖φ (σ y)‖ = ‖φ y‖ := by
      apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hm.ne').mp
      rw [← norm_pow, ← norm_pow, ← map_pow, ← map_pow, ← map_pow, hy]
      rw [map_pow,show σ 2 = 2 by simp [← one_add_one_eq_two]]
    have h₂ : σ (c y) = c (σ y) := by rw [← AlgEquiv.mul_apply, mul_comm, AlgEquiv.mul_apply]
    apply φ.injective
    rw [map_mul, h₂, map_mul, map_mul, hc.eq, hc.eq, RCLike.star_def,
      Complex.mul_conj', Complex.mul_conj', h₁]
  obtain ⟨r,hr⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (y * c y)).mpr hg
  refine ⟨r, (algebraMap ℚ E).injective ?_⟩
  rw [map_pow,hr,mul_pow,← map_pow,hy,map_pow,map_pow]
  simp [two_mul,pow_add,← one_add_one_eq_two]

theorem abelianRadical_dvd {E : Type*} [Field E] [NumberField E] [IsAbelianGalois ℚ E]
    {m d : ℕ} (hm : 0 < m) {y : E} (hy : y^m = 2^d) :
    m ∣ 2*d := by
  obtain ⟨r,hr⟩ := abelianRadical_norm hm hy
  have h := congrArg (padicValRat 2) hr
  have he : padicValRat 2 2 = 1 := by simpa using padicValRat.self Nat.one_lt_two
  rw [padicValRat.pow,padicValRat.pow,he,mul_one] at h
  exact_mod_cast (show (m:ℤ) ∣ ((2*d : ℕ) : ℤ) from ⟨_,h.symm⟩)

theorem abelianRadical_degree {E L : Type*} [Field E] [NumberField E] [IsAbelianGalois ℚ E]
    [Field L] [Algebra E L] [FiniteDimensional E L] {m : ℕ} (hm : 0 < m)
    {α : L} (hα : α^m = 2) :
    m ∣ 2 * Module.finrank E L := by
  apply abelianRadical_dvd hm (y := Algebra.norm E α)
  rw [← map_pow,hα]
  rw [← Algebra.norm_algebraMap (R := E) (S := L) (2:E)]
  simp [← one_add_one_eq_two]

end MersennePrimes
