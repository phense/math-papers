module

public import MersennePrimes.RoughPrimeSpan
public import MersennePrimes.RoughPairForms
import Mathlib.Tactic

/-! Bound the total reciprocal mass of squarefree products of large primes. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

open scoped Classical

@[expose] def roughParts (η X : ℝ) :=
  (Icc 1 ⌊X⌋₊).filter fun n ↦ Squarefree n ∧ freeThrough (X^η) n

theorem mem_roughParts {η X : ℝ} (hx : 0 ≤ X) {n : ℕ} :
    n ∈ roughParts η X ↔ 0 < n ∧ (n:ℝ) ≤ X ∧ Squarefree n ∧ freeThrough (X^η) n := by
  rw [roughParts,mem_filter,mem_Icc,Nat.le_floor_iff hx]
  exact and_assoc

theorem roughParts_dvd {η X : ℝ} (hx : 0 ≤ X) {d n : ℕ}
    (hn : n ∈ roughParts η X) (hd : d ∣ n) : d ∈ roughParts η X := by
  obtain ⟨hp,hu,hs,hf⟩ := (mem_roughParts hx).mp hn
  exact (mem_roughParts hx).mpr ⟨Nat.pos_of_dvd_of_pos hd hp,
    (Nat.cast_le.mpr (Nat.le_of_dvd hp hd)).trans hu,
    hs.squarefree_of_dvd hd,freeThrough_of_dvd hf hd⟩

theorem roughParts_product {η X : ℝ} (hx : 0 ≤ X) :
    (∑ n ∈ roughParts η X, 1/(n:ℝ)) ≤
      ∏ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ ↦ X^η < p), (1+1/(p:ℝ)) := by
  rw [prod_one_add]
  apply sum_le_sum_of_injOn Nat.primeFactors
  · intro a ha b hb he
    have hs := ((mem_roughParts hx).mp ha).2.2.1
    have ht := ((mem_roughParts hx).mp hb).2.2.1
    exact (Nat.prod_primeFactors_of_squarefree hs).symm.trans
      ((congrArg (fun T : Finset ℕ ↦ ∏ p ∈ T, p) he).trans (Nat.prod_primeFactors_of_squarefree ht))
  · intro S hS
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hS
    obtain ⟨hn',hu,_,hf⟩ := (mem_roughParts hx).mp hn
    refine mem_powerset.mpr fun p hp ↦ ?_
    obtain ⟨h,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn' hd).trans
      (Nat.le_floor hu),h⟩,hf p h hd⟩
  · intro n hn
    rw [prod_div_distrib,prod_const_one,← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree ((mem_roughParts hx).mp hn).2.2.1]
  · exact fun _ _ _ ↦ prod_nonneg (fun _ _ ↦ by positivity)

theorem roughParts_mass {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, (∑ n ∈ roughParts η X, 1/(n:ℝ)) ≤ exp (1/η+1) := by
  filter_upwards [primeSpan_uniform hη zero_le_one zero_lt_one,
    eventually_gt_atTop 1] with X he hx
  have hx0 := zero_lt_one.trans hx
  refine (roughParts_product (η := η) hx0.le).trans ?_
  refine (Real.prod_one_add_le_exp_sum _ fun p ↦ by positivity).trans (exp_le_exp.mpr ?_)
  refine he _ le_rfl _ fun p hp ↦ ?_
  obtain ⟨h,hl⟩ := mem_filter.mp hp
  obtain ⟨hu,hp⟩ := Nat.mem_primesLE.mp h
  rw [rpow_one]
  exact ⟨hp,hl,((Nat.le_floor_iff hx0.le).mp hu).trans
    (le_mul_of_one_le_left hx0.le (one_le_rpow hx.le hη.le))⟩

end MersennePrimes
