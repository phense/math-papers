module

public import MersennePrimes.LogCutoffOrder
public import MersennePrimes.LowOrderUnion
public import MersennePrimes.LogCutoffCubes
import Mathlib.Tactic

/-! Every prime-power order either misses the tests, is small, or forces a cubic congruence. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem orderCutoff_dvd {X : ℝ} (hx : 2 ≤ X) {q : ℕ} (hq : q ∈ orderDyad X) :
    0 < orderOf (2 : ZMod q) ∧ orderOf (2 : ZMod q) ∣ q-1 := by
  obtain ⟨hp,hl,_⟩ := (mem_orderDyad (by linarith : 0 ≤ X)).mp hq
  have h2 : 2 < q := by exact_mod_cast hx.trans_lt hl
  let : Fact q.Prime := ⟨hp⟩
  have hn : (2 : ZMod q) ≠ 0 := by
    have h : ((2:ℕ) : ZMod q) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) h2
    simpa using h
  have hd := ZMod.orderOf_dvd_card_sub_one hn
  exact ⟨Nat.pos_of_dvd_of_pos hd (by omega),hd⟩

theorem cutoffOrder_single {n l : ℕ} (hn : 0 < n) (hp : l.Prime) (hd : l ∣ n)
    (hu : n.primeFactors.card ≤ 1) : n ≤ l^2 ∨ l^3 ∣ n := by
  have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩
  have he : n.primeFactors = {l} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hm) (by rwa [card_singleton])).symm
  have h := Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [he,prod_singleton] at h
  rcases le_or_gt (n.factorization l) 2 with h1|h1
  · exact Or.inl (h ▸ Nat.pow_le_pow_right hp.pos h1)
  exact Or.inr ((pow_dvd_pow l (show 3 ≤ n.factorization l from h1)).trans h.symm.dvd)

@[expose] def cutoffMiss (X : ℝ) :=
  (orderDyad X).filter fun q ↦ (cutoffOrderFactors X q).card = 0

@[expose] def powerOrderDyad (X : ℝ) :=
  (orderDyad X).filter fun q : ℕ ↦ (orderOf (2 : ZMod q)).primeFactors.card ≤ 1

theorem powerOrderDyad_cover {X : ℝ} (hx : 2 ≤ X) :
    powerOrderDyad X ⊆ cutoffMiss X ∪ lowOrderUnion ⌊(X^cutoffPower)^2⌋₊ ∪ cutoffCubes X := by
  intro q hq
  obtain ⟨hq,hw⟩ := mem_filter.mp hq
  have hx1 : 1 < X := by linarith
  have hx0 := zero_lt_one.trans hx1
  obtain ⟨hn,hd⟩ := orderCutoff_dvd hx hq
  by_cases h : (cutoffOrderFactors X q).card = 0
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hq,h⟩))
  obtain ⟨l,hl⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨hl,hd'⟩ := mem_filter.mp hl
  obtain ⟨hp,_,hu⟩ := (mem_cutoffPrimes hx1).mp hl
  rcases cutoffOrder_single hn hp hd' hw with h1|h1
  · have hh : ((l^2:ℕ):ℝ) ≤ (X^cutoffPower)^2 := by
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) hu _
    exact mem_union_left _ (mem_union_right _
      (mem_lowOrderUnion ((mem_orderDyad hx0.le).mp hq).1 hn (h1.trans (Nat.le_floor hh))))
  exact mem_union_right _ (cutoffCubes_cover hx1 hl hq (h1.trans hd))

end MersennePrimes
