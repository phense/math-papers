module

public import MersennePrimes.PrimitiveOnly
import Mathlib.Tactic

/-! The intrinsic-factor rule used to normalize cyclotomic values at base two. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

open scoped Classical

@[expose] def intrinsicIndex (n p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ ∃ j : ℕ, 0 < j ∧ n = p^j * factorOrder p

theorem intrinsicIndex_dvd {n p : ℕ} (h : intrinsicIndex n p) :
    p ∣ n ∧ p ∣ mersenne n := by
  obtain ⟨_,_,j,hj,rfl⟩ := h
  exact ⟨dvd_mul_of_dvd_left (dvd_pow_self p hj.ne') _,
    factorOrder_dvd.mp (dvd_mul_left _ _)⟩

theorem intrinsicIndex_max {n p r : ℕ} (h : intrinsicIndex n p) (hr : r.Prime)
    (hd : r ∣ n) : r ≤ p := by
  obtain ⟨hp,ho,j,_,rfl⟩ := h
  rcases hr.dvd_mul.mp hd with h1 | h2
  · exact ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h1)).le
  have he := h2.trans (factorOrder_dvd_predecessor hp ho)
  exact (Nat.le_of_dvd (by have := hp.one_lt; omega) he).trans (Nat.sub_le p 1)

theorem intrinsicIndex_unique {n p r : ℕ} (h : intrinsicIndex n p) (h' : intrinsicIndex n r) :
    p = r := le_antisymm (intrinsicIndex_max h' h.1 (intrinsicIndex_dvd h).1)
      (intrinsicIndex_max h h'.1 (intrinsicIndex_dvd h').1)

@[expose] def intrinsicFactor (n : ℕ) :=
  if h : ∃ p, intrinsicIndex n p then h.choose else 1

@[expose] def primitiveValue (n : ℕ) := Nat.cyclotomicEval n 2 / intrinsicFactor n

theorem intrinsicFactor_eq {n p : ℕ} (h : intrinsicIndex n p) :
    intrinsicFactor n = p := by
  have he : ∃ r, intrinsicIndex n r := ⟨p,h⟩
  rw [intrinsicFactor,dite_eq_left he]
  exact intrinsicIndex_unique he.choose_spec h

theorem intrinsicFactor_one {n : ℕ} (h : n.Coprime (mersenne n)) :
    intrinsicFactor n = 1 := by
  have hn : ¬∃ r, intrinsicIndex n r := by
    rintro ⟨r,hr⟩
    obtain ⟨hd,hv⟩ := intrinsicIndex_dvd hr
    exact hr.1.ne_one (Nat.eq_one_of_dvd_coprimes h hd hv)
  rw [intrinsicFactor,dite_eq_right hn]

theorem primitiveValue_of_coprime {n : ℕ} (h : n.Coprime (mersenne n)) :
    primitiveValue n = Nat.cyclotomicEval n 2 := by
  rw [primitiveValue,intrinsicFactor_one h,Nat.div_one]

end MersennePrimes
