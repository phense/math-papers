module

public import MersennePrimes.RadicalChoice
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Tactic

/-! The two-generator fields for the sieve, with the exact absolute degree. -/

public section
noncomputable section
namespace MersennePrimes
open NumberField Polynomial

@[expose] def radicalPair (n r : ℕ) (K : Type*) [Field K] [NumberField K] : Prop :=
  ∃ ζ α : K, IsPrimitiveRoot ζ n ∧ α^r = 2 ∧ Algebra.adjoin ℚ ({ζ,α} : Set K) = ⊤

theorem radicalPair_of_tower {E K : Type*} [Field E] [NumberField E] [Field K]
    [NumberField K] [Algebra E K] {n r : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ E]
    {α : K} (ha : α^r = 2) (ht : Algebra.adjoin E ({α} : Set K) = ⊤) :
    radicalPair n r K := by
  let ζ := IsCyclotomicExtension.zeta n ℚ E
  have hz : IsPrimitiveRoot ζ n := IsCyclotomicExtension.zeta_spec n ℚ E
  refine ⟨algebraMap E K ζ,α,hz.map_of_injective (algebraMap E K).injective,ha,?_⟩
  have he : Algebra.adjoin ℚ ({ζ} : Set E) = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hz
  have hc := Algebra.adjoin_eq_adjoin_union ℚ {ζ} ({α} : Set K) he
  rw [ht,Subalgebra.restrictScalars_top,Set.image_singleton,Set.singleton_union] at hc
  exact hc.symm

set_option maxHeartbeats 800000 in
theorem radicalPair_exists {m t j n : ℕ} (h : radicalChoice m t j) (hn : 0 < n) (hd : m ∣ n) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      radicalPair n (t*j) K ∧ Module.finrank ℚ K = n.totient*t := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let E := CyclotomicField n ℚ
  let _ : IsCyclotomicExtension {n} ℚ E := CyclotomicField.isCyclotomicExtension n ℚ
  let _ : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {n} ℚ E
  have hz := IsCyclotomicExtension.zeta_spec n ℚ E
  obtain ⟨s,hs,hs'⟩ := radicalChoice_seed h hn hd hz
  let K := (X^t-C s).SplittingField
  let _ : IsSplittingField E K (X^t-C s) := IsSplittingField.splittingField _
  let _ : FiniteDimensional E K := IsSplittingField.finiteDimensional K (X^t-C s)
  let _ : NumberField K := NumberField.of_module_finite E K
  let _ : NeZero t := ⟨h.1.ne'⟩
  have hζ := radicalPrimitive hn hz ((dvd_mul_right t j).trans (h.2.2.1.trans hd))
  let a := rootOfSplitsXPowSubC h.1 s K
  have ha : a^t = algebraMap E K s := rootOfSplitsXPowSubC_pow s K
  refine ⟨K,inferInstance,inferInstance,radicalPair_of_tower (E := E) (α := a) ?_ ?_,?_⟩
  · rw [pow_mul,ha,← map_pow,hs']
    simp [← one_add_one_eq_two]
  · exact Algebra.adjoin_root_eq_top_of_isSplittingField hζ
      (abelianRadical_irreducible h.1 hs) ha
  · rw [abelianRadical_rank (L := K) h.1 hs hζ, IsCyclotomicExtension.Rat.finrank n E]

end MersennePrimes
