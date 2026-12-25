module

public import MersennePrimes.BasisIndex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! An elementary discriminant bound from a basis of algebraic integers with bounded conjugates. -/

public section
noncomputable section
namespace MersennePrimes
open NumberField Module

theorem complexDet_bound {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ)
    (h : ∀ i j, ‖M i j‖ ≤ 2) :
    ‖M.det‖ ≤ (Fintype.card I * (2:ℝ))^Fintype.card I := by
  let n := Fintype.card I
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm I, (2:ℝ)^n := by
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      rw [Units.smul_def,zsmul_eq_mul,norm_mul,Complex.norm_intCast,
        ← Int.cast_abs,← Nat.cast_natAbs,Int.units_natAbs,Nat.cast_one,one_mul,norm_prod]
      simpa only [Finset.prod_const, Finset.card_univ, n] using
        (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i ↦ ‖M (σ i) i‖)
          (g := fun _ ↦ (2:ℝ)) (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ h (σ i) i))
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,nsmul_eq_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow n) (by positivity)

theorem integralBasis_height {K I : Type*} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    (b : Basis I ℚ K) (hi : ∀ i, IsIntegral ℤ (b i)) (hh : ∀ i (σ : K →ₐ[ℚ] ℂ), ‖σ (b i)‖ ≤ 2) :
    |(NumberField.discr K : ℝ)| ≤ (((finrank ℚ K : ℝ)*2)^finrank ℚ K)^2 := by
  classical
  let e : I ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq
    ((finrank_eq_card_basis b).symm.trans (AlgHom.card ℚ K ℂ).symm)
  refine (integralBasis_bound b hi e).trans ?_
  have h := complexDet_bound (Algebra.embeddingsMatrixReindex ℚ ℂ b e)
    (fun i j ↦ hh i (e j))
  rw [← finrank_eq_card_basis b] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem integralBasis_log {K I : Type*} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    (b : Basis I ℚ K) (hi : ∀ i, IsIntegral ℤ (b i)) (hh : ∀ i (σ : K →ₐ[ℚ] ℂ), ‖σ (b i)‖ ≤ 2) :
    Real.log |(NumberField.discr K : ℝ)| + finrank ℚ K ≤ 4 * (finrank ℚ K : ℝ)^2 := by
  have hn : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hd : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero K)
  have he := Real.log_le_log hd (integralBasis_height b hi hh)
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat] at he
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < (finrank ℚ K : ℝ)*2)
  nlinarith only [hn,he,mul_le_mul_of_nonneg_left hl hn.le]

end MersennePrimes
