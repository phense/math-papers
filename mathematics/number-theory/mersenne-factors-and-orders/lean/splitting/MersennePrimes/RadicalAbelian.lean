module

public import MersennePrimes.RadicalBase
import Mathlib.Tactic

/-! The radical part stays cyclic of constant degree over all the cyclotomic bases. -/

public section
noncomputable section
namespace MersennePrimes
open NumberField Polynomial

theorem radicalPair_abelian {m t j n : ℕ} {E K : Type*} [Field E] [NumberField E]
    [Field K] [NumberField K] [Algebra E K] [IsCyclotomicExtension {n} ℚ E]
    (h : radicalChoice m t j) (hn : 0 < n) (hd : m ∣ n) (hk : radicalPair n (t*j) K) :
    IsAbelianGalois E K ∧ Module.finrank E K = t := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero t := ⟨h.1.ne'⟩
  let _ : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {n} ℚ E
  obtain ⟨a,ha,ht⟩ := radicalPair_over (E := E) hn hk
  obtain ⟨s,hs,he⟩ := radicalChoice_sign (E := E) h hn hd ha
  have hζ := radicalPrimitive hn (IsCyclotomicExtension.zeta_spec n ℚ E)
    ((dvd_mul_right t j).trans (h.2.2.1.trans hd))
  obtain ⟨ζ,hz⟩ := hζ
  let _ : IsSplittingField E K (X^t-C s) := by
    constructor
    · rw [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C]
      exact X_pow_sub_C_splits_of_isPrimitiveRoot
        (((mem_primitiveRoots h.1).mp hz).map_of_injective (algebraMap E K).injective) he
    · rw [eq_top_iff,← ht]
      apply Algebra.adjoin_mono
      rw [Set.singleton_subset_iff,mem_rootSet_of_ne (X_pow_sub_C_ne_zero h.1 s)]
      simp [he]
  have hi := abelianRadical_irreducible h.1 hs
  have hr : (primitiveRoots t E).Nonempty := ⟨ζ,hz⟩
  let _ : IsGalois E K := isGalois_of_isSplittingField_X_pow_sub_C hr hi K
  let _ : IsCyclic Gal(K/E) := isCyclic_of_isSplittingField_X_pow_sub_C hr hi K
  exact ⟨⟨⟩,finrank_of_isSplittingField_X_pow_sub_C hr hi K⟩

theorem radicalPair_rank {m t j n : ℕ} {K : Type*} [Field K] [NumberField K]
    (h : radicalChoice m t j) (hn : 0 < n) (hd : m ∣ n) (hk : radicalPair n (t*j) K) :
    Module.finrank ℚ K = n.totient*t := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let E := CyclotomicField n ℚ
  let _ : IsCyclotomicExtension {n} ℚ E := CyclotomicField.isCyclotomicExtension n ℚ
  obtain ⟨i⟩ := radicalPair_map hk
  let _ : Algebra E K := i.toAlgebra
  rw [← Module.finrank_mul_finrank ℚ E K, (radicalPair_abelian (E := E) h hn hd hk).2,
    IsCyclotomicExtension.Rat.finrank n E]

end MersennePrimes
