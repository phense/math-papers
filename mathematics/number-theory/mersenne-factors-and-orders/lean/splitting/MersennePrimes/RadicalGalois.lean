module

public import MersennePrimes.RadicalPair
import Mathlib.Tactic

/-! Normality and absence of real places from the two generators. -/

public section
noncomputable section
namespace MersennePrimes
open NumberField Polynomial

theorem radicalPair_complex {n r : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 2 < n) (h : radicalPair n r K) : IsTotallyComplex K := by
  obtain ⟨_,_,hz,_,_⟩ := h
  exact nrRealPlaces_eq_zero_iff.mp (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hn hz)

theorem radicalPair_galois {n r : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 0 < n) (hr : 0 < r) (hd : r ∣ n) (h : radicalPair n r K) : IsGalois ℚ K := by
  obtain ⟨ζ,α,hz,ha,ht⟩ := h
  obtain ⟨ξ,hξ⟩ := radicalPrimitive hn hz hd
  let f : ℚ[X] := (X^n-C 1)*(X^r-C 2)
  have hf : f ≠ 0 := mul_ne_zero (X_pow_sub_C_ne_zero hn 1) (X_pow_sub_C_ne_zero hr 2)
  have h₂ : algebraMap ℚ K 2 = 2 := by simp [← one_add_one_eq_two]
  let _ : IsSplittingField ℚ K f := by
    constructor
    · unfold f
      rw [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_pow,
        Polynomial.map_pow,map_X,map_C,map_C,map_one,h₂]
      exact Splits.mul (X_pow_sub_C_splits_of_isPrimitiveRoot hz hz.pow_eq_one)
        (X_pow_sub_C_splits_of_isPrimitiveRoot ((mem_primitiveRoots hr).mp hξ) ha)
    · rw [eq_top_iff,← ht]
      apply Algebra.adjoin_mono
      intro x hx
      rw [mem_rootSet_of_ne hf]
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · simp [f,hz.pow_eq_one]
      · rw [Set.mem_singleton_iff.mp hx]
        simp [f,ha,h₂]
  let _ : Normal ℚ K := Normal.of_isSplittingField f
  exact ⟨⟩

end MersennePrimes
