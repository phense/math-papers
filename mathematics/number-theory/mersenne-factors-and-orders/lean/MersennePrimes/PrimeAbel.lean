module

public import MersennePrimes.PrimeAverage
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-! Transfer relative density zero to reciprocal sums by signed summation by parts. -/

public section
noncomputable section
namespace MersennePrimes
open Filter Finset Topology
open scoped Classical

theorem signed_prefix_abel {g : ℕ → ℝ} {C : ℝ} (h : ∀ n : ℕ, ∑ k ∈ Icc 1 n, g k ≤ C)
    (N : ℕ) : ∑ k ∈ Icc 1 N, g k / k ≤ C := by
  have aux (n : ℕ) (hn : 1 ≤ n) :
      ∑ k ∈ Icc 1 n, g k / k + (C - ∑ k ∈ Icc 1 n, g k)/n ≤ C := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
        ext k
        simp only [mem_insert,mem_Icc]
        omega
      have hh := div_le_div_of_nonneg_left (sub_nonneg.mpr (h n)) (Nat.cast_pos.mpr hn)
        (Nat.cast_le.mpr (Nat.le_succ n))
      rw [he,sum_insert (by simp),sum_insert (by simp)]
      simp only [div_eq_mul_inv] at ih hh ⊢
      linarith
  by_cases hn : N = 0
  · simpa [hn] using h 0
  exact (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (h N)) (Nat.cast_nonneg N))).trans
    (aux N (Nat.pos_of_ne_zero hn))

theorem primesLE_filter (n : ℕ) :
    (Icc 1 n).filter Nat.Prime = Nat.primesLE n := by
  ext q
  rw [mem_filter,mem_Icc,Nat.mem_primesLE]
  exact ⟨fun h ↦ ⟨h.1.2,h.2⟩,fun h ↦ ⟨⟨h.2.one_le,h.1⟩,h.2⟩⟩

theorem zero_density_prefix {S : Set ℕ} (hS : PaperLib.Nat.HasRelativePrimeDensity S 0)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, ∀ n : ℕ, ∑ q ∈ Nat.primesLE n, (flag S q - δ) ≤ C := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((((flag_density S _).mp hS).eventually (gt_mem_nhds hd)).and (eventually_ge_atTop 2))
  refine ⟨N,fun n ↦ ?_⟩
  rw [← primesLE_filter, sum_sub_distrib,sum_const,nsmul_eq_mul]
  by_cases hn : N ≤ n
  · obtain ⟨hh,h2⟩ := hN n hn
    have hc : (0:ℝ) < ((Icc 1 n).filter Nat.Prime).card :=
      Nat.cast_pos.mpr (PaperLib.Nat.one_le_card_filter_prime_Icc h2)
    have hlt := (div_lt_iff₀ hc).mp hh
    linarith
  have hb : ∑ q ∈ (Icc 1 n).filter Nat.Prime, flag S q ≤ (n:ℝ) := by
    refine le_trans (sum_le_sum (s := (Icc 1 n).filter Nat.Prime)
      (fun q _ ↦ (flag_bounds S q).2)) ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr ((card_filter_le _ _).trans (by simp))
  exact (sub_le_self _ (by positivity)).trans (hb.trans (Nat.cast_le.mpr (le_of_not_ge hn)))

@[expose] def primeRecip (S : Set ℕ) (n : ℕ) : ℝ :=
  ∑ q ∈ Nat.primesLE n with q ∈ S, 1/(q:ℝ)

theorem zero_density_recip {S : Set ℕ} (hS : PaperLib.Nat.HasRelativePrimeDensity S 0)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, ∀ n : ℕ, primeRecip S n ≤ C + δ * ∑ q ∈ Nat.primesLE n, 1/(q:ℝ) := by
  obtain ⟨C,hC⟩ := zero_density_prefix hS hd
  let g := fun q : ℕ ↦ if q.Prime then (flag S q - δ) else 0
  have h : ∀ n, ∑ q ∈ Icc 1 n, g q ≤ C := by
    intro n
    simpa only [g,← sum_filter,primesLE_filter] using hC n
  refine ⟨C,fun n ↦ ?_⟩
  have hh := signed_prefix_abel h n
  simp only [g,ite_div,zero_div,← sum_filter,primesLE_filter,sub_div,sum_sub_distrib] at hh
  rw [← sub_le_iff_le_add,primeRecip,sum_filter,mul_sum]
  simpa only [flag,ite_div,zero_div,← mul_div_assoc,mul_one] using hh

end MersennePrimes
