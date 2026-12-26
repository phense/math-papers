module

public import MersennePrimes.RadicalDegree
public import Mathlib.FieldTheory.KummerExtension
import Mathlib.Tactic

/-! A binomial over an abelian number field attains its full degree after the necessary halving. -/

public section
noncomputable section
namespace MersennePrimes
open NumberField Polynomial

theorem abelianRadical_minpoly {E L : Type*} [Field E] [NumberField E] [IsAbelianGalois ℚ E]
    [Field L] [Algebra E L] [FiniteDimensional E L] {m : ℕ} (hm : 0 < m)
    {s : E} (hs : (Odd m ∧ s = 2) ∨ s^2 = 2) {α : L} (hα : α^m = algebraMap E L s) :
    minpoly E α = X^m-C s := by
  let F := IntermediateField.adjoin E ({α} : Set L)
  let a : F := ⟨α,IntermediateField.mem_adjoin_simple_self E α⟩
  have ha : a^m = algebraMap E F s := by
    apply Subtype.ext
    simpa [a] using hα
  have hd : m ∣ Module.finrank E F := by
    rcases hs with ⟨ho,rfl⟩ | he
    · have h : a^m = 2 := by simpa [← one_add_one_eq_two] using ha
      exact (Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left (abelianRadical_degree hm h)
    · have h : a^(2*m) = 2 := by
        rw [mul_comm,pow_mul,ha,← map_pow,he]
        simp [← one_add_one_eq_two]
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
        (abelianRadical_degree (by positivity) h)
  have hlo := Nat.le_of_dvd Module.finrank_pos hd
  have hi := IsIntegral.of_finite E α
  apply Eq.symm
  apply minpoly.unique_of_degree_le_degree_minpoly E α (monic_X_pow_sub_C _ hm.ne')
  · simp [hα]
  · rw [degree_X_pow_sub_C hm,degree_eq_natDegree (minpoly.ne_zero hi),
      ← IntermediateField.adjoin.finrank hi,Nat.cast_le]
    exact hlo

theorem abelianRadical_irreducible {E : Type*} [Field E] [NumberField E] [IsAbelianGalois ℚ E]
    {m : ℕ} (hm : 0 < m) {s : E} (hs : (Odd m ∧ s = 2) ∨ s^2 = 2) :
    Irreducible (X^m-C s) := by
  let L := (X^m-C s).SplittingField
  let _ : IsSplittingField E L (X^m-C s) := IsSplittingField.splittingField _
  let _ : FiniteDimensional E L := IsSplittingField.finiteDimensional L (X^m-C s)
  let _ : NeZero m := ⟨hm.ne'⟩
  have ha := rootOfSplitsXPowSubC_pow (n := m) s L
  rw [← abelianRadical_minpoly hm hs ha]
  exact minpoly.irreducible (IsIntegral.of_finite _ _)

theorem abelianRadical_rank {E L : Type*} [Field E] [NumberField E] [IsAbelianGalois ℚ E]
    [Field L] [Algebra E L] [NumberField L] {m : ℕ} (hm : 0 < m) {s : E}
    (hs : (Odd m ∧ s = 2) ∨ s^2 = 2) (hz : (primitiveRoots m E).Nonempty)
    [IsSplittingField E L (X^m-C s)] :
    Module.finrank ℚ L = Module.finrank ℚ E * m := by
  rw [← Module.finrank_mul_finrank ℚ E L,finrank_of_isSplittingField_X_pow_sub_C hz
    (abelianRadical_irreducible hm hs) L]

end MersennePrimes
