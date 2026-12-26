module

public import MersennePrimes.RadicalLift
import Mathlib.Tactic

/-! Choose a cyclotomic subfield and identify the correct sign of the binomial in it. -/

public section
noncomputable section
namespace MersennePrimes
open NumberField Polynomial

theorem radicalPair_map {n r : ℕ} {K : Type*} [Field K] [NumberField K]
    [NeZero n] (h : radicalPair n r K) : Nonempty (CyclotomicField n ℚ →ₐ[ℚ] K) := by
  obtain ⟨ζ,_,hz,_,_⟩ := h
  let E := CyclotomicField n ℚ
  let _ : IsCyclotomicExtension {n} ℚ E := CyclotomicField.isCyclotomicExtension n ℚ
  let _ : IsSplittingField ℚ E (X^n-1) :=
    IsCyclotomicExtension.isSplittingField_X_pow_sub_one n ℚ E
  refine ⟨IsSplittingField.lift E (X^n-1) ?_⟩
  rw [Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_one]
  exact X_pow_sub_one_splits hz

theorem radicalChoice_sign {m t j n : ℕ} {E K : Type*} [Field E] [NumberField E]
    [Field K] [NumberField K] [Algebra E K] [IsCyclotomicExtension {n} ℚ E]
    (h : radicalChoice m t j) (hn : 0 < n) (hd : m ∣ n) {a : K} (ha : a^(t*j) = 2) :
    ∃ s : E, (Odd t ∧ s = 2 ∨ s^2 = 2) ∧ a^t = algebraMap E K s := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have h₂ : algebraMap E K 2 = 2 := by simp [← one_add_one_eq_two]
  obtain ⟨s,_,hs⟩ := radicalChoice_seed h hn hd (IsCyclotomicExtension.zeta_spec n ℚ E)
  rw [pow_mul] at ha
  rcases h.2.2.2 with ⟨ho,rfl⟩ | ⟨_,rfl⟩
  · rw [pow_one] at ha
    exact ⟨2,Or.inl ⟨ho,rfl⟩,ha.trans h₂.symm⟩
  have he : (a^t)^2 = (algebraMap E K s)^2 := by rw [← map_pow,hs,h₂,ha]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · exact ⟨s,Or.inr hs,he⟩
  · exact ⟨-s,Or.inr (by rwa [neg_sq]),by rwa [map_neg]⟩

end MersennePrimes
