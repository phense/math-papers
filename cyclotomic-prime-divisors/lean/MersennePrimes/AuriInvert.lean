module

public import MersennePrimes.AuriPart
import Mathlib.Tactic

/-! Recover multiplicative factors from constant products over divisors. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

theorem divisor_products_one {M : Type*} [CommMonoid M] (f : ℕ → M) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ t : ℕ, t ∣ n → ∏ d ∈ t.divisors, f d = 1) : f n = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he := h n dvd_rfl
    have hu : ∏ d ∈ n.properDivisors, f d = 1 := by
      refine prod_eq_one fun d hd ↦ ?_
      obtain ⟨hdn,hl⟩ := Nat.mem_properDivisors.mp hd
      exact ih d hl (Nat.pos_of_mem_properDivisors hd).ne' (fun t ht ↦ h t (ht.trans hdn))
    rwa [← Nat.cons_self_properDivisors hn,prod_cons,hu,mul_one] at he

theorem divisor_products_constant {M : Type*} [CommMonoid M] (f : ℕ → M) {n : ℕ}
    (hn : 1 < n) {c : M} (hc : IsUnit c)
    (h : ∀ t : ℕ, t ∣ n → ∏ d ∈ t.divisors, f d = c) : f n = 1 := by
  let g := fun d : ℕ ↦ if d = 1 then 1 else f d
  have hh : f 1 = c := by simpa using h 1 (one_dvd _)
  have he : g n = 1 := by
    refine divisor_products_one g (by omega) ?_
    intro t ht
    have ht0 := Nat.pos_of_dvd_of_pos ht (by omega : 0 < n)
    have h1 := (Nat.one_mem_divisors.mpr ht0.ne')
    refine hc.mul_left_cancel ?_
    have h' := h t ht
    rw [← mul_prod_erase _ _ h1,hh] at h'
    rw [← mul_prod_erase _ _ h1,show g 1 = 1 by simp [g],one_mul,mul_one]
    refine Eq.trans (congrArg (c * ·) (prod_congr rfl fun d hd ↦ ?_)) h'
    exact ite_eq_right (mem_erase.mp hd).1
  simpa only [g,ite_eq_right hn.ne'] using he

theorem auriPart_prime_prod {σ : ℤ} (hs : σ^2 = 1) {p m : ℕ}
    (hp : p.Prime) (ho : Odd p) (hm : Odd m) (hc : p.Coprime m) :
    (∏ d ∈ m.divisors, auriPart σ (p*d)) * auri σ m = auri σ (p*m) := by
  rw [← auriPart_prod hs (ho.mul hm),divisors_coprime_prod hp.ne_zero
    (by obtain ⟨k,hk⟩ := hm; omega) hc,hp.prod_divisors]
  simp only [one_mul,auriPart_prod hs hm]

end MersennePrimes
