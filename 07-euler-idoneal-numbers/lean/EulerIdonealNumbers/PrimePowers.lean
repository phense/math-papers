module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-!
# Pairing successive prime powers in a Riesz mean

At scale t² the terms for p^(2j) and p^(2j+1) together cost at most 8/3
times the term for p^j at scale t. This comparison uses no hypothesis on zeros.
-/

@[expose] public section

open ArithmeticFunction Finset

namespace MathPapers.EulerIdonealNumbers

noncomputable def weight (x m : ℕ) : ℝ := Λ m * (1 - (m : ℝ) / x)

noncomputable def mean (x : ℕ) : ℝ := ∑ m ∈ range x, weight x m

theorem weight_nonneg {x m : ℕ} (hm : m < x) : 0 ≤ weight x m := by
  have hx : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  exact mul_nonneg vonMangoldt_nonneg (sub_nonneg.mpr ((div_le_iff₀ hx).mpr
    (by rw [one_mul]; exact_mod_cast hm.le)))

private theorem pair_cost {t a : ℕ} (ha : a < t) (hp : 2 ≤ a.minFac)
    (he : (Λ (a * a * a.minFac) : ℝ) = Λ a) :
    weight (t * t) (a * a) + max 0 (weight (t * t) (a * a * a.minFac)) ≤
      8 / 3 * weight t a := by
  have ht : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hat : (a : ℝ) ≤ t := by exact_mod_cast ha.le
  have hp' : (2 : ℝ) ≤ a.minFac := by exact_mod_cast hp
  have haa : (Λ (a * a) : ℝ) = Λ a := by
    rw [← sq, vonMangoldt_apply_pow (by decide : 2 ≠ 0)]
  simp only [weight, haa, he, Nat.cast_mul]
  rw [mul_left_comm (8 / 3 : ℝ), add_max, max_le_iff]
  constructor
  · rw [add_zero]
    apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
    field_simp
    nlinarith [sq_nonneg ((t : ℝ) - a)]
  · rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hp' (show 0 ≤ (a : ℝ) * a by positivity),
      sq_nonneg (9 * (a : ℝ) - 4 * t)]

private noncomputable def charge (t a m : ℕ) : ℝ :=
  (if a * a = m then weight (t * t) (a * a) else 0) +
  (if a * a * a.minFac = m then max 0 (weight (t * t) (a * a * a.minFac)) else 0)

private theorem charge_nonneg {t a : ℕ} (ha : a < t) (m : ℕ) : 0 ≤ charge t a m := by
  have hw := weight_nonneg (Nat.mul_self_lt_mul_self ha)
  unfold charge
  split_ifs <;> positivity

private theorem sum_charge {t a : ℕ} (ha : a < t) (hpp : IsPrimePow a) :
    ∑ m ∈ range (t * t), charge t a m ≤ 8 / 3 * weight t a := by
  have hp := Nat.minFac_prime hpp.ne_one
  have he : (Λ (a * a * a.minFac) : ℝ) = Λ a := by
    obtain ⟨p, k, hpr, hk, rfl⟩ := hpp
    rw [hpr.nat_prime.pow_minFac hk.ne', ← pow_add, ← pow_succ,
      vonMangoldt_apply_pow (by omega), vonMangoldt_apply_pow hk.ne']
  simp only [charge, sum_add_distrib, sum_ite_eq, mem_range, Nat.mul_self_lt_mul_self ha,
    ite_true]
  apply le_trans _ (pair_cost ha hp.two_le he)
  gcongr
  split <;> simp

private theorem covered {t m : ℕ} (hm : m < t * t) (hp : IsPrimePow m) (h : ¬ m.Prime) :
    ∃ a ∈ (range t).filter IsPrimePow, weight (t * t) m ≤ charge t a m := by
  obtain ⟨p, k, hp, hk, rfl⟩ := hp
  have hk2 : 2 ≤ k := by
    by_contra!
    rw [show k = 1 by omega, pow_one] at h
    exact h hp.nat_prime
  let j := k / 2
  have hj : 0 < j := by unfold j; omega
  have ht : p ^ j < t := by
    apply Nat.mul_self_lt_mul_self_iff.mp
    rw [← pow_add]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right hp.nat_prime.pos (by unfold j; omega)) hm
  refine ⟨p ^ j, mem_filter.mpr ⟨mem_range.mpr ht, p, j, hp, hj, rfl⟩, ?_⟩
  unfold charge
  have hw := weight_nonneg (Nat.mul_self_lt_mul_self ht)
  rcases (show k = j + j ∨ k = j + j + 1 by unfold j; omega) with he | he
  · have eq : p ^ j * p ^ j = p ^ k := by rw [← pow_add, ← he]
    rw [ite_eq_left eq, eq]
    exact le_add_of_nonneg_right (by split <;> simp)
  · have eq : p ^ j * p ^ j * (p ^ j).minFac = p ^ k := by
      rw [hp.nat_prime.pow_minFac hj.ne', ← pow_add, ← pow_succ, ← he]
    rw [ite_eq_left eq, eq]
    exact le_add_of_nonneg_of_le (by split <;> positivity) (le_max_right _ _)

/-- The total weight of all proper prime powers, relative to a shorter Riesz mean. -/
theorem prime_power_bound (t : ℕ) :
    ∑ m ∈ range (t * t), (if m.Prime then 0 else weight (t * t) m) ≤ 8 / 3 * mean t := by
  let A := (range t).filter IsPrimePow
  calc
    _ ≤ ∑ m ∈ range (t * t), ∑ a ∈ A, charge t a m := by
      apply sum_le_sum
      intro m hm
      have hn : ∀ a ∈ A, 0 ≤ charge t a m :=
        fun a ha ↦ charge_nonneg (mem_range.mp (mem_filter.mp ha).1) m
      split
      · exact sum_nonneg hn
      next h =>
        by_cases hp : IsPrimePow m
        · obtain ⟨a, ha, he⟩ := covered (mem_range.mp hm) hp h
          exact he.trans (single_le_sum hn ha)
        · simpa [weight, vonMangoldt_apply, hp] using sum_nonneg hn
    _ ≤ ∑ a ∈ A, 8 / 3 * weight t a := by
      rw [sum_comm]
      exact sum_le_sum fun _ ha ↦ sum_charge (mem_range.mp (mem_filter.mp ha).1)
        (mem_filter.mp ha).2
    _ ≤ _ := by
      rw [← mul_sum, mean]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun a ha _ ↦ weight_nonneg (mem_range.mp ha)) (by norm_num)

end MathPapers.EulerIdonealNumbers
