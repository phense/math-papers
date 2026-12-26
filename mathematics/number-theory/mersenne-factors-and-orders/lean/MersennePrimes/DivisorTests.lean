module

public import MersennePrimes.KummerScale
import Mathlib.Tactic

/-! Power-residue exceptions compared directly with the prime factors of the order. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

open scoped Classical

@[expose] def orderDiscount (s : ℝ) (q : ℕ) :=
  s^(orderOf (2 : ZMod q)).primeFactors.card

theorem divisor_test_alternative {l q : ℕ} (hl : l.Prime) (hq : q.Prime) (hd : l ∣ q-1) :
    l ∈ (orderOf (2 : ZMod q)).primeFactors ∨ splitTest l q := by
  let d := orderOf (2 : ZMod q)
  have h2 : 2 < q := by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hd
    have := hl.two_le
    omega
  let : Fact q.Prime := ⟨hq⟩
  have hn : (2 : ZMod q) ≠ 0 := by
    have h : ((2:ℕ) : ZMod q) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) h2
    simpa using h
  have hq' : d ∣ q-1 := ZMod.orderOf_dvd_card_sub_one hn
  by_cases he : l ∣ d
  · exact Or.inl (Nat.mem_primeFactors.mpr ⟨hl,he,
      ne_zero_of_dvd_ne_zero (Nat.sub_pos_of_lt hq.one_lt).ne' hq'⟩)
  have hc := (hl.coprime_iff_not_dvd.mpr he).symm
  have he' : d ∣ l*((q-1)/l) := by rwa [Nat.mul_div_cancel' hd]
  exact Or.inr ⟨hd,orderOf_dvd_iff_pow_eq_one.mp (hc.dvd_of_dvd_mul_left he')⟩

theorem orderDiscount_le {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) {S : Finset ℕ}
    (hS : ∀ l ∈ S, l.Prime) {q : ℕ} (hq : q.Prime) (h : ∀ l ∈ S, ¬splitTest l q) :
    orderDiscount s q ≤ divisorDiscount s S q := by
  refine pow_le_pow_of_le_one hs hu (card_le_card ?_)
  intro l hl
  obtain ⟨hl,hg⟩ := mem_filter.mp hl
  exact (divisor_test_alternative (hS _ hl) hq hg).resolve_right (h _ hl)

theorem orderDiscount_sum {X s : ℝ} (hx : 0 ≤ X) (hs : 0 ≤ s) (hu : s ≤ 1)
    {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime) :
    ∑ q ∈ orderDyad X, orderDiscount s q ≤
      ∑ q ∈ orderDyad X, divisorDiscount s S q + ∑ l ∈ S, ((splitDyad l X).card:ℝ) := by
  have he : ∑ l ∈ S, ((splitDyad l X).card:ℝ) =
      ∑ q ∈ orderDyad X, ∑ l ∈ S, if splitTest l q then (1:ℝ) else 0 := by
    rw [sum_comm (s := orderDyad X)]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [he,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  by_cases h : ∀ l ∈ S, ¬splitTest l q
  · exact (orderDiscount_le hs hu hS ((mem_orderDyad hx).mp hq).1 h).trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ by split <;> norm_num))
  push Not at h
  obtain ⟨l,hl,h⟩ := h
  have h1 : (1:ℝ) ≤ ∑ l ∈ S, if splitTest l q then (1:ℝ) else 0 := by
    simpa only [h,↓reduceIte] using single_le_sum (f := fun l ↦
      if splitTest l q then (1:ℝ) else 0) (fun _ _ ↦ by split <;> norm_num) hl
  exact (pow_le_one₀ hs hu).trans (h1.trans
    (le_add_of_nonneg_left (by unfold divisorDiscount; positivity)))

end MersennePrimes
