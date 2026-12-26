module

public import MersennePrimes.RadicalMinimal
public import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.Tactic

/-! Select the same radical and binomial degree at every cyclotomic sieve level. -/

public section
noncomputable section
namespace MersennePrimes
open NumberField Polynomial

theorem radicalSquareRoot {E : Type*} [Field E] {ζ : E} (h : IsPrimitiveRoot ζ 8) :
    (ζ-ζ^3)^2 = 2 := by
  have he : ζ^4 = -1 :=
    (h.pow (by decide : 0 < 8) (by decide : 8 = 4*2)).eq_neg_one_of_two_right
  calc
    _ = ζ^2-2*ζ^4+ζ^2*ζ^4 := by ring
    _ = 2 := by rw [he]; ring

@[expose] def radicalChoice (m t j : ℕ) :=
  0 < t ∧ m ≤ 4*t ∧ t*j ∣ m ∧ ((Odd t ∧ j = 1) ∨ (8 ∣ m ∧ j = 2))

theorem radicalChoice_exists {m : ℕ} (hm : 0 < m) :
    ∃ t j : ℕ, radicalChoice m t j := by
  by_cases h : 8 ∣ m
  · refine ⟨m/2,2,by omega,by omega,?_,Or.inr ⟨h,rfl⟩⟩
    exact dvd_of_eq (by omega)
  by_cases h₁ : 4 ∣ m
  · refine ⟨m/4,1,by omega,by omega,?_,Or.inl ⟨?_,rfl⟩⟩
    · exact ⟨4,by omega⟩
    · exact ⟨m/8,by omega⟩
  by_cases h₂ : 2 ∣ m
  · refine ⟨m/2,1,by omega,by omega,?_,Or.inl ⟨?_,rfl⟩⟩
    · exact ⟨2,by omega⟩
    · exact ⟨m/4,by omega⟩
  exact ⟨m,1,hm,by omega,by simp,Or.inl ⟨⟨m/2,by omega⟩,rfl⟩⟩

theorem radicalChoice_pos {m t j : ℕ} (h : radicalChoice m t j) : 0 < t*j := by
  refine Nat.mul_pos h.1 ?_
  rcases h.2.2.2 with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide

theorem radicalPrimitive {E : Type*} [Field E] {ζ : E} {n r : ℕ}
    (hn : 0 < n) (hz : IsPrimitiveRoot ζ n) (hr : r ∣ n) :
    (primitiveRoots r E).Nonempty := by
  obtain ⟨k,hk⟩ := hr
  have h : 0 < r := Nat.pos_of_dvd_of_pos ⟨k,hk⟩ hn
  exact ⟨ζ^k,(mem_primitiveRoots h).mpr (hz.pow hn (by rw [hk,mul_comm]))⟩

theorem radicalChoice_seed {E : Type*} [Field E] {m t j n : ℕ} {ζ : E}
    (h : radicalChoice m t j) (hn : 0 < n) (hd : m ∣ n) (hz : IsPrimitiveRoot ζ n) :
    ∃ s : E, (Odd t ∧ s = 2 ∨ s^2 = 2) ∧ s^j = 2 := by
  rcases h.2.2.2 with ⟨ho,rfl⟩ | ⟨h₈,rfl⟩
  · exact ⟨2,Or.inl ⟨ho,rfl⟩,pow_one _⟩
  obtain ⟨ξ,hξ⟩ := radicalPrimitive hn hz (h₈.trans hd)
  have he := radicalSquareRoot ((mem_primitiveRoots (by decide : 0 < 8)).mp hξ)
  exact ⟨_,Or.inr he,he⟩

end MersennePrimes
