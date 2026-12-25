module

public import MersennePrimes.SevenLarge
import Mathlib.Tactic

/-! The zero weight counts exactly the survivors, each giving an exponent with no small prime factor. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem discount_zero (S : Finset ℕ) (q : ℕ) :
    divisorDiscount 0 S q = if ∀ l ∈ S, ¬ l ∣ q-1 then 1 else 0 := by
  split
  · rename_i h
    have hh : (S.filter fun l ↦ l ∣ q-1) = ∅ := by
      exact filter_eq_empty_iff.mpr h
    simp [divisorDiscount,hh]
  · rename_i h
    push Not at h
    obtain ⟨l,hl,hd⟩ := h
    exact zero_pow (card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,hd⟩⟩).ne'

theorem seven_rough_lower :
    ∃ η c : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < c ∧ ∀ᶠ X : ℝ in atTop,
      c*(X/(log X)^2) ≤ ((sevenWindow X (sevenTests (X^η))).card:ℝ) := by
  obtain ⟨η,hη,hη',h⟩ := seven_discount_lower
  obtain ⟨c,hc,he⟩ := h 0 le_rfl zero_le_one
  refine ⟨η,c,hη,hη',hc,?_⟩
  filter_upwards [he,eventually_ge_atTop 0] with X hd hx
  simp only [sub_zero,Real.rpow_two,discount_zero] at hd
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hd
  rw [← seven_missed hx]
  exact hd

theorem seven_rough_factor {η X : ℝ} (hx : 8 ≤ X) {q : ℕ}
    (h : q ∈ sevenWindow X (sevenTests (X^η))) {l : ℕ} (hl : l ∈ (q/2).primeFactors) :
    X^η < l := by
  obtain ⟨_,_,h3,_,_,_,_,ht⟩ := seven_half hx h
  have hx0 : 0 < X := by linarith
  by_contra! hle
  exact ht l ((mem_sevenTests (by positivity)).mpr
    ⟨Nat.prime_of_mem_primeFactors hl,seven_odd_factor h3 hl,hle⟩)
    (Nat.dvd_of_mem_primeFactors hl)

theorem seven_rough_card {η X : ℝ} (hη : 0 < η) (hx : 8 ≤ X) {q : ℕ}
    (h : q ∈ sevenWindow X (sevenTests (X^η))) : (q/2).primeFactors.card ≤ ⌊1/η⌋₊ := by
  obtain ⟨_,hu,h3,_⟩ := seven_half hx h
  exact large_divisors_card hη (by linarith) (by omega : 0 < q/2) hu.le fun _ hl ↦
    ⟨Nat.prime_of_mem_primeFactors hl,Nat.dvd_of_mem_primeFactors hl,seven_rough_factor hx h hl⟩

end MersennePrimes
