module

public import MersennePrimes.GreedyCover
public import MersennePrimes.PrimeMass
import Mathlib.Tactic

/-! Multipliers divisible by some of the covering primes have small total loss. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

@[expose] def sieveProd (S : Finset ℕ) : ℝ := ∏ s ∈ S, (1 - 1/(s:ℝ))

theorem sieveProd_lower (S : Finset ℕ) (hs : ∀ s ∈ S, 1 ≤ s) :
    1 - (∑ s ∈ S, 1/(s:ℝ)) ≤ sieveProd S := by
  unfold sieveProd
  induction S using Finset.induction_on with
  | empty => simp
  | @insert s S h ih =>
    have hp : (1:ℝ) ≤ s := by exact_mod_cast hs s (mem_insert_self _ _)
    have hq : 0 ≤ 1 - 1/(s:ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le one_pos hp
      |>.trans_eq (by norm_num))
    rw [prod_insert h,sum_insert h]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (fun t ht ↦ hs t (mem_insert_of_mem ht))) hq)
    nlinarith only [show 0 ≤ 1/(s:ℝ) * (∑ t ∈ S, 1/(t:ℝ)) by positivity]

theorem divisors_log_sum {k : ℕ} (hk : 0 < k) {S : Finset ℕ}
    (hs : ∀ s ∈ S, s.Prime ∧ s ∣ k) : ∑ s ∈ S, Real.log s ≤ Real.log k := by
  have he := log_radical_le hk
  rw [← sum_filter] at he
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) he
  · intro s h
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(hs s h).2,hk.ne'⟩,(hs s h).1⟩
  · intro s h _
    exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp h).2.one_le)

theorem divisors_reciprocal {w : ℝ} (hw : 0 < w) (hl : 4 ≤ Real.log w)
    {k : ℕ} (hk : 0 < k) (hL : Real.log k ≤ 2*w)
    {S : Finset ℕ} (hs : ∀ s ∈ S, s.Prime ∧ w ≤ s ∧ s ∣ k) :
    ∑ s ∈ S, 1/(s:ℝ) ≤ 1/2 := by
  have hm : 4 * (S.card:ℝ) ≤ 2*w := by
    have hh := divisors_log_sum hk (S := S) (fun s h ↦ ⟨(hs s h).1,(hs s h).2.2⟩)
    have hu : ∑ _s ∈ S, (4:ℝ) ≤ ∑ s ∈ S, Real.log s :=
      sum_le_sum fun s h ↦ hl.trans (Real.log_le_log hw (hs s h).2.1)
    rw [sum_const,nsmul_eq_mul] at hu
    linarith
  calc
    _ ≤ ∑ _s ∈ S, 1/w := sum_le_sum fun s h ↦ one_div_le_one_div_of_le hw (hs s h).2.1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ hw]
      linarith

theorem missed_product_bound {w : ℝ} (hw : 0 < w) (hl : 4 ≤ Real.log w)
    {k : ℕ} (hk : 0 < k) (hL : Real.log k ≤ 2*w)
    (S : Finset ℕ) (hs : ∀ s ∈ S, s.Prime ∧ w ≤ s) :
    ∏ s ∈ S, miss s k ≤ 2 * sieveProd S := by
  let T := S.filter fun s ↦ s ∣ k
  have he : sieveProd T * (∏ s ∈ S, miss s k) = sieveProd S := by
    unfold sieveProd T
    rw [prod_filter, ← prod_mul_distrib]
    apply prod_congr rfl
    intro s _
    unfold miss
    split <;> simp
  have ht : 1/2 ≤ sieveProd T := by
    have hh := divisors_reciprocal hw hl hk hL (S := T) (fun s h ↦
      ⟨(hs s (mem_filter.mp h).1).1,(hs s (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩)
    exact le_trans (by linarith) (sieveProd_lower T
      (fun s h ↦ (hs s (mem_filter.mp h).1).1.one_le))
  have hp : 0 ≤ ∏ s ∈ S, miss s k := by
    refine prod_nonneg fun s h ↦ ?_
    have h1 : (1:ℝ) ≤ s := by exact_mod_cast (hs s h).1.one_le
    unfold miss
    split
    · norm_num
    exact sub_nonneg.mpr ((one_div_le_one_div_of_le one_pos h1).trans_eq (by norm_num))
  linarith [mul_le_mul_of_nonneg_right ht hp]

end MersennePrimes
