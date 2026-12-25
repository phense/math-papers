module

public import MersennePrimes.DivisorQuadratic
import Mathlib.Tactic

/-! Logarithmic contributions of full primary components, with an inclusive size cutoff. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

@[expose] def primaryPart (p q : ℕ) := q^(mersenne p).factorization q

@[expose] def primarySet (p : ℕ) (Y : ℝ) :=
  (mersenne p).primeFactors.filter fun q ↦ (primaryPart p q:ℝ) ≤ Y

@[expose] def primaryMass (p : ℕ) (Y : ℝ) :=
  ∑ q ∈ primarySet p Y, log (primaryPart p q)

theorem primaryPart_bounds {p q : ℕ} (h : q ∈ (mersenne p).primeFactors) :
    1 < q ∧ q ≤ primaryPart p q ∧ primaryPart p q ∣ mersenne p ∧
      (primaryPart p q).primeFactors.card = 1 := by
  obtain ⟨hp,_,hm⟩ := Nat.mem_primeFactors.mp h
  have he : (mersenne p).factorization q ≠ 0 := Finsupp.mem_support_iff.mp h
  exact ⟨hp.one_lt,le_self_pow₀ hp.one_lt.le he,(hp.pow_dvd_iff_le_factorization hm).mpr
    (le_refl _),by rw [primaryPart,Nat.primeFactors_prime_pow he hp,card_singleton]⟩

theorem primarySet_subset (p : ℕ) (Y : ℝ) : primarySet p Y ⊆ cappedFactors p Y := by
  intro q hq
  obtain ⟨h,hh⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨h,(Nat.cast_le.mpr (primaryPart_bounds h).2.1).trans hh⟩

theorem primaryMass_total {p : ℕ} (hp : 0 < p) :
    ∑ q ∈ (mersenne p).primeFactors, log (primaryPart p q) = log (mersenne p) := by
  have hh (q : ℕ) (h : q ∈ (mersenne p).primeFactors) : (primaryPart p q:ℝ) ≠ 0 := by
    obtain ⟨h1,h2,_⟩ := primaryPart_bounds h
    exact (Nat.cast_pos.mpr (by omega : 0 < primaryPart p q)).ne'
  rw [← log_prod hh,← Nat.cast_prod]
  unfold primaryPart
  rw [← Nat.prod_primeFactors_pow_factorization (mersenne_pos.mpr hp).ne']

theorem primaryMass_nonneg (p : ℕ) (Y : ℝ) : 0 ≤ primaryMass p Y := by
  refine sum_nonneg fun q hq ↦ log_nonneg ?_
  obtain ⟨h1,h2,_⟩ := primaryPart_bounds (mem_filter.mp hq).1
  exact_mod_cast (show 1 ≤ primaryPart p q by omega)

theorem primaryMass_bound (p : ℕ) {Y : ℝ} (hy : 1 ≤ Y) :
    primaryMass p Y ≤ ((cappedFactors p Y).card:ℝ)*log Y := by
  have ht (q : ℕ) (h : q ∈ primarySet p Y) : log (primaryPart p q) ≤ log Y := by
    obtain ⟨h1,h2,_⟩ := primaryPart_bounds (mem_filter.mp h).1
    exact log_le_log (Nat.cast_pos.mpr (by omega)) (mem_filter.mp h).2
  refine (sum_le_sum ht).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (primarySet_subset p Y)))
    (log_nonneg hy)

end MersennePrimes
