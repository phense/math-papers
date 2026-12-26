module

public import MersennePrimes.AuriSuccess
import Mathlib.Tactic

/-! Organize the surviving primes by their first index and control short complements. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

@[expose] def fiveIndices (η δ X : ℝ) :=
  (fivePool η δ X).image oddQuarterOrder

@[expose] def fiveFiber (η δ X : ℝ) (d : ℕ) :=
  (fivePool η δ X).filter fun q ↦ oddQuarterOrder q = d

theorem five_gap_short {η δ X : ℝ} (hx : 16 ≤ X) (h4 : 4 ≤ X^(δ/2)) {q : ℕ} (h : q ∈ fivePool η δ X)
    (hy : X/oddQuarterOrder q < X^η) : q = 4*oddQuarterOrder q+1 := by
  have hg := five_pool_gap h
  have hc := five_gap_clean hg
  have hdq := (five_gap_order hx h4 hg).2.2.2.2.1
  have hx8 : 8 ≤ X := by linarith
  have he := (five_quarter hx8 (mem_filter.mp hc).1).2.2.2.2.1
  have hh : oddQuarterOrder q = q/4 := by
    by_contra hn
    have hu := five_proper hx8 hc hdq hn
    have hp := (five_gap_order hx h4 hg).2.2.1
    have hp' : 0 < (oddQuarterOrder q:ℝ) := by exact_mod_cast (show 0 < oddQuarterOrder q by omega)
    rw [div_lt_iff₀' hp'] at hy
    exact hy.not_ge hu.le
  rw [← hh] at he
  exact he

theorem five_fiber_short {η δ X : ℝ} (hx : 16 ≤ X) (h4 : 4 ≤ X^(δ/2)) {d : ℕ} (hy : X/d < X^η) :
    (fiveFiber η δ X d).card ≤ 1 := by
  refine card_le_one.mpr fun q hq r hr ↦ ?_
  obtain ⟨hq,he⟩ := mem_filter.mp hq
  obtain ⟨hr,he'⟩ := mem_filter.mp hr
  have h₁ := five_gap_short hx h4 hq (by rw [he]; exact hy)
  have h₂ := five_gap_short hx h4 hr (by rw [he']; exact hy)
  rw [he] at h₁
  rw [he'] at h₂
  exact h₁.trans h₂.symm

theorem five_fiber_subset {η δ X : ℝ} (hx : 16 ≤ X) (h4 : 4 ≤ X^(δ/2)) (d : ℕ) :
    fiveFiber η δ X d ⊆ oddTestMultiples η X d := by
  intro q hq
  obtain ⟨h,rfl⟩ := mem_filter.mp hq
  have hg := five_pool_gap h
  exact five_multiples (by linarith) (five_gap_clean hg) (five_gap_order hx h4 hg).2.2.2.2.1

theorem five_fibers_sum (η δ X : ℝ) :
    (∑ d ∈ fiveIndices η δ X, ((fiveFiber η δ X d).card:ℝ)) =
      (fivePool η δ X).card := by
  have hc : ∀ q ∈ fivePool η δ X, oddQuarterOrder q ∈ fiveIndices η δ X :=
    fun q h ↦ mem_image_of_mem _ h
  simpa only [fiveFiber,sum_const,nsmul_eq_mul,mul_one] using
    sum_fiberwise_of_maps_to hc (fun _ ↦ (1:ℝ))

end MersennePrimes
