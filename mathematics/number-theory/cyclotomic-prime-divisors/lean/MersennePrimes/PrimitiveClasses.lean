module

public import MersennePrimes.AuriValues
public import MersennePrimes.PrimitiveInfinitude
import Mathlib.Tactic

/-! Infinitely many distinct normalized values in both classes with the specified prime divisors. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem primitive_four_values_infinite :
    Set.Infinite {v : ℕ | (∃ m : ℕ, m % 8 = 4 ∧ v = primitiveValue m) ∧
      ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
        q ∣ v ∧ r ∣ v ∧ s ∣ v} := by
  obtain ⟨η,δ,c,_,_,_,_,hc,h⟩ := many_primitive_four_values
  rw [Set.infinite_iff_exists_gt]
  intro a
  obtain ⟨X,⟨V,hV,hw⟩,hx⟩ := ((h 0 zero_lt_one).and (eventually_gt_atTop (a:ℝ))).exists
  have hx0 : 0 < X := (Nat.cast_nonneg a).trans_lt hx
  have hh : 0 < (V.card:ℝ) := lt_of_lt_of_le (by positivity) hV
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.cast_pos.mp hh)
  obtain ⟨n,q,he,hv',hv'',h3,_⟩ := hw v hv
  obtain ⟨_,_,_,ho,_,_,_,_,_,_,_,hl,_,_,hz,_⟩ := he
  have ha : a < q := by exact_mod_cast hx.trans hl
  have ht : 0 < v := hv''.symm ▸ Nat.cyclotomicEval_pos (by decide : 1 < (2:ℕ))
  have hd : q ∣ v := by rw [hv'']; exact hz.dvd_cyclotomicEval
  have h8 : 4*n%8 = 4 := by obtain ⟨k,hk⟩ := ho; omega
  obtain ⟨p,hp,r,hr,s,hs,hpr,hps,hrs⟩ := two_lt_card.mp h3
  obtain ⟨hp,hp',_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hr,hr',_⟩ := Nat.mem_primeFactors.mp hr
  obtain ⟨hs,hs',_⟩ := Nat.mem_primeFactors.mp hs
  exact ⟨v,⟨⟨4*n,h8,hv'⟩,p,r,s,hp,hr,hs,hpr,hps,hrs,hp',hr',hs'⟩,
    ha.trans_le (Nat.le_of_dvd ht hd)⟩

theorem primitive_classes_infinite :
    Set.Infinite {v : ℕ | (∃ n : ℕ, n % 8 ≠ 4 ∧ v = primitiveValue n) ∧
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ v ∧ r ∣ v} ∧
    Set.Infinite {v : ℕ | (∃ m : ℕ, m % 8 = 4 ∧ v = primitiveValue m) ∧
      ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
        q ∣ v ∧ r ∣ v ∧ s ∣ v} :=
  ⟨primitive_values_infinite,primitive_four_values_infinite⟩

end MersennePrimes
