module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Tactic

/-! Compare the absolute discriminant to the determinant at an arbitrary integral family spanning over the rationals. -/

public section
noncomputable section
namespace MersennePrimes
open NumberField Module

open scoped NumberField

theorem integralBasis_index {K I : Type*} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    (b : Basis I ℚ K) (hi : ∀ i, IsIntegral ℤ (b i)) :
    ∃ z : ℤ, z ≠ 0 ∧ Algebra.discr ℚ b = (z:ℚ)^2 * (NumberField.discr K:ℚ) := by
  classical
  let c := integralBasis K
  let e := b.indexEquiv c
  let d := b.reindex e
  have he (i j) : IsIntegral ℤ (c.toMatrix d i j) := by
    have hj : IsIntegral ℤ (d j) := by simpa only [d,Basis.reindex_apply] using hi (e.symm j)
    let x : 𝓞 K := ⟨d j,hj⟩
    change IsIntegral ℤ ((integralBasis K).repr (algebraMap (𝓞 K) K x) i)
    rw [integralBasis_repr_apply]
    exact isIntegral_algebraMap
  have hm : IsIntegral ℤ (c.toMatrix d).det := IsIntegral.det he
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hm
  have h : Algebra.discr ℚ b = (z:ℚ)^2 * (NumberField.discr K:ℚ) := by
    have hg := Algebra.discr_of_matrix_vecMul c (c.toMatrix d)
    rw [c.toMatrix_map_vecMul d,← hz] at hg
    dsimp only [d] at hg
    rw [Basis.coe_reindex,Algebra.discr_reindex] at hg
    rw [coe_discr]
    simpa only [c,algebraMap_int_eq,Int.coe_castRingHom] using hg
  refine ⟨z,fun h0 ↦ Algebra.discr_not_zero_of_basis ℚ b ?_,h⟩
  rw [h,h0]
  simp

theorem integralBasis_bound {K I : Type*} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    (b : Basis I ℚ K) (hi : ∀ i, IsIntegral ℤ (b i)) (e : I ≃ (K →ₐ[ℚ] ℂ)) :
    |(NumberField.discr K : ℝ)| ≤ ‖(Algebra.embeddingsMatrixReindex ℚ ℂ b e).det‖^2 := by
  obtain ⟨z,hz,he⟩ := integralBasis_index b hi
  rw [← norm_pow,← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two,he,
    map_mul,map_pow,map_intCast,map_intCast,norm_mul,norm_pow,
    Complex.norm_intCast,Complex.norm_intCast]
  have h : (1:ℝ) ≤ |(z:ℝ)| := by
    rw [← Int.cast_abs,← Nat.cast_natAbs]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hz)
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ h)

end MersennePrimes
