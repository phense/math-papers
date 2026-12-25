module

public import MersennePrimes.RoughPairOrder
import Mathlib.Tactic

/-! Bound the number of primes in each fiber of the first index, including the short complement. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

@[expose] def sevenIndices (η δ X : ℝ) :=
  (sevenGap η δ X).image factorOrder

@[expose] def sevenFiber (η δ X : ℝ) (d : ℕ) :=
  (sevenGap η δ X).filter fun q ↦ factorOrder q = d

theorem seven_gap_short {η δ X : ℝ} (hx : 8 ≤ X) {q : ℕ} (h : q ∈ sevenGap η δ X)
    (hy : X/factorOrder q < X^η) : q = 2*factorOrder q+1 := by
  obtain ⟨_,_,hd,_,hdq,_⟩ := seven_gap_order hx h
  obtain ⟨_,hu,h3,he,_⟩ := seven_half hx (mem_filter.mp (seven_gap_clean h)).1
  obtain ⟨k,hk⟩ := hdq
  have hd0 : 0 < (factorOrder q:ℝ) := by exact_mod_cast (show 0 < factorOrder q by omega)
  have hc : k ∣ q/2 := ⟨factorOrder q,by rw [hk,mul_comm]⟩
  have hk0 := Nat.pos_of_dvd_of_pos hc (by omega : 0 < q/2)
  have hk' : (k:ℝ) < X^η := by
    refine lt_trans ?_ hy
    rw [lt_div_iff₀' hd0]
    rw [hk,Nat.cast_mul] at hu
    exact hu
  have he' : k = 1 := by
    by_contra hn
    have hh := seven_clean_free hx (seven_gap_clean h) _ (Nat.minFac_prime hn)
      ((Nat.minFac_dvd k).trans hc)
    exact hk'.not_ge (hh.le.trans (Nat.cast_le.mpr (Nat.le_of_dvd hk0 (Nat.minFac_dvd k))))
  rw [hk,he',mul_one] at he
  exact he

theorem seven_fiber_short {η δ X : ℝ} (hx : 8 ≤ X) {d : ℕ} (hy : X/d < X^η) :
    (sevenFiber η δ X d).card ≤ 1 := by
  refine card_le_one.mpr fun q hq r hr ↦ ?_
  obtain ⟨hq,he⟩ := mem_filter.mp hq
  obtain ⟨hr,he'⟩ := mem_filter.mp hr
  have h₁ := seven_gap_short hx hq (by rw [he]; exact hy)
  have h₂ := seven_gap_short hx hr (by rw [he']; exact hy)
  rw [he] at h₁
  rw [he'] at h₂
  exact h₁.trans h₂.symm

theorem seven_fiber_subset {η δ X : ℝ} (hx : 8 ≤ X) (d : ℕ) :
    sevenFiber η δ X d ⊆ sevenMultiples η X d := by
  intro q hq
  obtain ⟨h,rfl⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨seven_gap_clean h,(seven_gap_order hx h).2.2.2.2.1⟩

theorem seven_fibers_sum (η δ X : ℝ) :
    (∑ d ∈ sevenIndices η δ X, ((sevenFiber η δ X d).card:ℝ)) =
      (sevenGap η δ X).card := by
  have hc : ∀ q ∈ sevenGap η δ X, factorOrder q ∈ sevenIndices η δ X :=
    fun q h ↦ mem_image_of_mem _ h
  simpa only [sevenFiber,sum_const,nsmul_eq_mul,mul_one] using
    sum_fiberwise_of_maps_to hc (fun _ ↦ (1:ℝ))

end MersennePrimes
