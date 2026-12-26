module

public import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Tactic

/-! Average the local correction in the sieve for p and k*p+1.
All products and sums are finite. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

/-- Product of local corrections at the primes in s dividing k. -/
@[expose] def localProduct (s : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ q ∈ s, if q ∣ k then 1 + c q else 1

theorem localProduct_multiples (s : Finset ℕ) (c : ℕ → ℝ) (M : ℕ) {p : ℕ}
    (hs : ∀ q ∈ s, q.Prime) (hp : p.Prime) (hn : p ∉ s) :
    ∑ k ∈ Icc 1 M with p ∣ k, localProduct s c k =
    ∑ j ∈ Icc 1 (M/p), localProduct s c j := by
  symm
  refine sum_bij (fun j _ ↦ j*p) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hl hp.pos,
      (Nat.le_div_iff_mul_le hp.pos).mp hu⟩, dvd_mul_left _ _⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_right hp.pos he
  · intro k hk
    obtain ⟨hm,hd⟩ := mem_filter.mp hk
    obtain ⟨hl, hu⟩ := mem_Icc.mp hm
    refine ⟨k/p, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hd) hp.pos,
      Nat.div_le_div_right hu⟩, Nat.div_mul_cancel hd⟩
  · intro j _
    apply prod_congr rfl
    intro q hq
    have hne : ¬ q ∣ p := fun h ↦ hn (((Nat.prime_dvd_prime_iff_eq (hs q hq) hp).mp h) ▸ hq)
    simp [(hs q hq).dvd_mul, hne]

/-- Nonnegative local increments permit an upper mean with independent 1/p factors. -/
theorem localProduct_mean (s : Finset ℕ) (c : ℕ → ℝ) (M : ℕ)
    (hs : ∀ q ∈ s, q.Prime) (hc : ∀ q ∈ s, 0 ≤ c q) :
    ∑ k ∈ Icc 1 M, localProduct s c k ≤ (M : ℝ) * ∏ q ∈ s, (1 + c q / q) := by
  induction s using Finset.induction_on generalizing M with
  | empty => simp [localProduct, Nat.card_Icc]
  | @insert p s hn ih =>
    have hp := hs p (mem_insert_self _ _)
    have hcp := hc p (mem_insert_self _ _)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (mem_insert_of_mem hq)
    have hc' : ∀ q ∈ s, 0 ≤ c q := fun q hq ↦ hc q (mem_insert_of_mem hq)
    have hprod : 0 ≤ ∏ q ∈ s, (1 + c q / q) :=
      prod_nonneg fun q hq ↦ add_nonneg zero_le_one (div_nonneg (hc' q hq) (Nat.cast_nonneg _))
    have hadd (k : ℕ) : localProduct (insert p s) c k =
        localProduct s c k + c p * (if p ∣ k then localProduct s c k else 0) := by
      unfold localProduct
      rw [prod_insert hn]
      split <;> ring
    have hd : ((M/p : ℕ) : ℝ) ≤ (M : ℝ) / p := by
      apply (le_div_iff₀ (Nat.cast_pos.mpr hp.pos)).mpr
      exact_mod_cast Nat.div_mul_le_self M p
    simp_rw [hadd]
    rw [sum_add_distrib, ← mul_sum, ← sum_filter, localProduct_multiples s c M hs' hp hn,
      prod_insert hn]
    exact (add_le_add (ih M hs' hc') (mul_le_mul_of_nonneg_left
      ((ih (M/p) hs' hc').trans (mul_le_mul_of_nonneg_right hd hprod)) hcp)).trans_eq (by ring)

private def stepFactor (p : ℕ) : ℝ := ((p : ℝ) / (p - 1 : ℝ)) ^ 2 - 1

private theorem stepFactor_bounds (p : ℕ) (hp : 3 ≤ p) :
    0 ≤ stepFactor p ∧ 1 + stepFactor p / p ≤
      (p : ℝ)^2 / (((p : ℝ)-2)*(p+2)) := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hu : (0 : ℝ) < p := by linarith
  have ha : (0 : ℝ) < p-1 := by linarith
  have hb : (0 : ℝ) < p-2 := by linarith
  have hc : stepFactor p ≤ 4 / (p : ℝ) := by
    unfold stepFactor
    field_simp
    nlinarith [sq_nonneg ((p : ℝ)-3)]
  constructor
  · unfold stepFactor
    field_simp
    linarith
  · calc
      _ ≤ 1 + (4 / (p : ℝ)) / p := by gcongr
      _ ≤ _ := by field_simp; linarith

private theorem odd_product (M : ℕ) :
    ∏ j ∈ range M, ((2*(j : ℝ)+3)^2 / ((2*j+1)*(2*j+5))) =
      3 * (2*(M : ℝ)+1) / (2*M+3) := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [prod_range_succ, ih]
    push_cast
    field_simp
    ring

private def oddSlots (M : ℕ) := (range M).image (fun j ↦ 2*j+3)

private theorem oddSlots_lower {M q : ℕ} (h : q ∈ oddSlots M) : 3 ≤ q := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  omega

private theorem stepFactor_product (M : ℕ) :
    ∏ q ∈ (oddSlots M).filter Nat.Prime, (1 + stepFactor q / q) ≤ 3 := by
  rw [prod_filter]
  calc
    _ ≤ ∏ q ∈ oddSlots M, (q : ℝ)^2 / (((q : ℝ)-2)*(q+2)) := by
      apply prod_le_prod₀
      · intro q hq
        have h := (stepFactor_bounds q (oddSlots_lower hq)).1
        split <;> positivity
      · intro q hq
        obtain ⟨hl, hu⟩ := stepFactor_bounds q (oddSlots_lower hq)
        split
        · exact hu
        · exact (le_add_of_nonneg_right (div_nonneg hl (Nat.cast_nonneg _))).trans hu
    _ = 3 * (2*(M : ℝ)+1) / (2*M+3) := by
      rw [oddSlots, prod_image (by intro i _ j _ he; dsimp at he; omega), ← odd_product]
      refine prod_congr rfl fun j _ ↦ ?_
      push_cast
      ring
    _ ≤ _ := by apply (div_le_iff₀ (by positivity)).mpr; linarith

private theorem oddSlots_factors {k M : ℕ} (hk : 0 < k) (hm : k ≤ M) :
    ((2*k).primeFactors.erase 2) = ((oddSlots M).filter Nat.Prime).filter (· ∣ k) := by
  ext q
  simp only [mem_erase, Nat.mem_primeFactors, mem_filter]
  constructor
  · rintro ⟨hne, hq, hd, _⟩
    have hqk := (hq.dvd_mul.mp hd).resolve_left
      (fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
    refine ⟨⟨?_, hq⟩, hqk⟩
    have hle := Nat.le_of_dvd hk hqk
    have h2 := hq.two_le
    obtain ⟨i,hi⟩ := hq.odd_of_ne_two hne
    exact mem_image.mpr ⟨i-1, mem_range.mpr (by omega), by omega⟩
  · rintro ⟨⟨hs,hq⟩,hd⟩
    have := oddSlots_lower hs
    exact ⟨by omega,hq,dvd_mul_of_dvd_right hd _,by positivity⟩

private theorem totient_localProduct {k M : ℕ} (hk : 0 < k) (hm : k ≤ M) :
    (((2*k : ℕ) : ℝ) / (2*k).totient)^2 =
      4 * localProduct ((oddSlots M).filter Nat.Prime) stepFactor k := by
  have ht : 2 ∈ (2*k).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right _ _, by positivity⟩
  rw [Nat.div_totient_eq_prod_primeFactors (by positivity), ← prod_pow, ← mul_prod_erase _ _ ht,
    oddSlots_factors hk hm, localProduct, ← prod_filter]
  norm_num [stepFactor]

/-- The factor 2 in the linear-form sieve is present even when k is odd. -/
theorem totient_correction_mean (M : ℕ) :
    ∑ k ∈ Icc 1 M, (((2*k : ℕ) : ℝ) / (2*k).totient)^2 ≤ 12 * (M : ℝ) := by
  have hs := localProduct_mean ((oddSlots M).filter Nat.Prime) stepFactor M
    (fun _ h ↦ (mem_filter.mp h).2)
    (fun q h ↦ (stepFactor_bounds q (oddSlots_lower (mem_filter.mp h).1)).1)
  calc
    _ = 4 * ∑ k ∈ Icc 1 M, localProduct ((oddSlots M).filter Nat.Prime) stepFactor k := by
      rw [mul_sum]
      exact sum_congr rfl fun _ h ↦ totient_localProduct (mem_Icc.mp h).1 (mem_Icc.mp h).2
    _ ≤ 4 * ((M : ℝ) * 3) :=
      mul_le_mul_of_nonneg_left (hs.trans
        (mul_le_mul_of_nonneg_left (stepFactor_product M) (Nat.cast_nonneg _))) (by norm_num)
    _ = _ := by ring

end MersennePrimes
