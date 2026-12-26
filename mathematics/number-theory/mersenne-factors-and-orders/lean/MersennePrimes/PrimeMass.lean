module

public import MersennePrimes.TotientMean
import Mathlib.Tactic

/-! A finite reciprocal bound on powers of real intervals. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

theorem log_radical_le {d : ℕ} (hd : 0 < d) :
    (∑ p ∈ d.divisors, if p.Prime then Real.log p else 0) ≤ Real.log d := by
  have he : d.divisors.filter Nat.Prime = d.primeFactors := by
    ext p
    simp [Nat.mem_divisors, Nat.mem_primeFactors, and_comm, and_left_comm]
  have hpos : ∀ p ∈ d.primeFactors, (0 : ℝ) < p :=
    fun p h ↦ Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors h).pos
  rw [← sum_filter, he, ← Real.log_prod (fun p h ↦ (hpos p h).ne')]
  exact Real.log_le_log (prod_pos hpos)
    (by simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)))

theorem log_prime_multiples (N : ℕ) :
    (∑ p ∈ N.primesLE, ((N/p : ℕ) : ℝ) * Real.log p) ≤ N * Real.log N := by
  have he : (Icc 1 N).filter Nat.Prime = N.primesLE := by
    ext p
    rw [mem_filter, mem_Icc, Nat.mem_primesLE]
    exact ⟨fun h ↦ ⟨h.1.2,h.2⟩, fun h ↦ ⟨⟨h.2.one_le,h.1⟩,h.2⟩⟩
  have ht := Nat.sum_Icc_sum_divisors N
    (fun p _ ↦ if p.Prime then Real.log (p : ℝ) else 0)
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_ite, mul_zero] at ht
  rw [← he, sum_filter, ← ht]
  apply le_trans (b := ∑ _p ∈ Icc 1 N, Real.log N)
  · refine sum_le_sum fun d h ↦ ?_
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    exact (log_radical_le hl).trans (Real.log_le_log
      (Nat.cast_pos.mpr hl) (Nat.cast_le.mpr hu))
  · simp [Nat.card_Icc]

theorem log_prime_mass (N : ℕ) :
    ∑ p ∈ N.primesLE, Real.log p / p ≤ 2 * Real.log N := by
  by_cases hn : N = 0
  · simp [hn]
  have hN := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero hn)
  apply le_of_mul_le_mul_left _ hN
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ N.primesLE, 2 * (((N/p : ℕ) : ℝ) * Real.log p) := by
      refine sum_le_sum fun p h ↦ ?_
      obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp h
      have hnp : N ≤ 2 * ((N/p)*p) := by
        have h1 := Nat.div_add_mod N p
        have h2 := Nat.mod_lt N hp.pos
        have h3 := Nat.mul_le_mul_right p (Nat.div_pos hle hp.pos)
        nlinarith
      have hreal : (N : ℝ) ≤ 2 * (((N/p : ℕ) : ℝ) * p) := by exact_mod_cast hnp
      have hlog := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp.one_le)
      have := Nat.cast_pos (α := ℝ) |>.mpr hp.pos
      rw [← mul_div_assoc, div_le_iff₀ this]
      nlinarith only [mul_le_mul_of_nonneg_right hreal hlog]
    _ ≤ _ := by
      rw [← mul_sum]
      linarith [log_prime_multiples N]

/-- Every prime set in (T,T^m] has reciprocal mass at most 2m. -/
theorem prime_mass_block {s : Finset ℕ} {T : ℝ} (hT : 1 < T) (m : ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) ≤ T^m) :
    ∑ p ∈ s, 1 / (p : ℝ) ≤ 2 * (m : ℝ) := by
  let N := ⌊T^m⌋₊
  have hpos : 0 < T := by linarith
  have hN : 1 ≤ N := Nat.le_floor (by simpa using one_le_pow₀ hT.le (n := m))
  have hsub : s ⊆ N.primesLE := fun p h ↦
    Nat.mem_primesLE.mpr ⟨Nat.le_floor (hs p h).2.2, (hs p h).1⟩
  apply le_of_mul_le_mul_left _ (Real.log_pos hT)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ s, Real.log p / p := by
      apply sum_le_sum
      intro p h
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (Real.log_le_log hpos (hs p h).2.1.le) (Nat.cast_nonneg _)
    _ ≤ ∑ p ∈ N.primesLE, Real.log p / p := by
      refine sum_le_sum_of_subset_of_nonneg hsub fun p h _ ↦ ?_
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp h).2.one_le))
        (Nat.cast_nonneg _)
    _ ≤ 2 * Real.log N := log_prime_mass N
    _ ≤ 2 * Real.log (T^m) := mul_le_mul_of_nonneg_left
      (Real.log_le_log (Nat.cast_pos.mpr hN) (Nat.floor_le (by positivity))) (by norm_num)
    _ = _ := by rw [Real.log_pow]; ring

end MersennePrimes
