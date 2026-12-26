module

public import MersennePrimes.JointHits
public import MersennePrimes.JointDepth
import Mathlib.Tactic

/-! The screened splitting set and the weight supplied by each surviving prime. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

open scoped Classical

@[expose] def jointScreened (m : ℕ) (x : ℝ) :=
  missedDivisors (splitDyad m x) (jointScreen m (jointDepth x))

theorem mem_jointScreened {m q : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    q ∈ jointScreened m x ↔ q.Prime ∧ x < q ∧ (q:ℝ) ≤ 2*x ∧ splitTest m q ∧
      ∀ p ∈ jointScreen m (jointDepth x), ¬ p ∣ q-1 := by
  rw [jointScreened,missedDivisors,mem_filter,splitDyad,mem_filter,mem_orderDyad hx]
  tauto

theorem splitTest_product (m q : ℕ) :
    splitTest m q ↔ m * orderOf (2 : ZMod q) ∣ q-1 := by
  constructor
  · intro h
    exact (Nat.dvd_div_iff_mul_dvd h.1).mp (orderOf_dvd_iff_pow_eq_one.mpr h.2)
  intro h
  have hd := (dvd_mul_right m _).trans h
  exact ⟨hd,orderOf_dvd_iff_pow_eq_one.mp ((Nat.dvd_div_iff_mul_dvd hd).mpr h)⟩

theorem jointTest_of_split {m r q : ℕ} (h : splitTest m q) (hd : r ∣ m) :
    jointTest m r q := by
  have hh := (mul_dvd_mul_right hd (orderOf (2 : ZMod q))).trans
    ((splitTest_product m q).mp h)
  exact ⟨h.1,((splitTest_product r q).mpr hh).2⟩

theorem jointScreened_weight {m r : ℕ} (hd : r ∣ m) {f : ℝ → ℝ} {F x : ℝ}
    (hf : jointBump f F) (hl : ∀ t ∈ Set.Icc (1:ℝ) 2, 1 ≤ f t) (hx : 2 ≤ x) :
    ((jointScreened m x).card:ℝ)*log x ≤
      weightedSift (Nat.primesLE ⌊3*x⌋₊) (jointScreen m (jointDepth x)) (jointWeight m r f x) := by
  have hx₀ : 0 < x := by linarith
  calc
    _ = ∑ _q ∈ jointScreened m x, log x := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ q ∈ jointScreened m x, jointWeight m r f x q := by
      refine sum_le_sum fun q hq ↦ ?_
      obtain ⟨_,ha,hb,hs,_⟩ := (mem_jointScreened hx₀.le).mp hq
      rw [jointWeight,ite_eq_left (jointTest_of_split hs hd)]
      have he := hl ((q:ℝ)/x) ⟨(one_le_div hx₀).mpr ha.le,(div_le_iff₀ hx₀).mpr hb⟩
      exact (log_le_log hx₀ ha.le).trans (le_mul_of_one_le_right
        (log_nonneg (by linarith)) he)
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun q h _ ↦
        jointWeight_nonneg m r hf hx q (mem_filter.mp h).1)
      intro q hq
      obtain ⟨hp,_,hb,_,hs⟩ := (mem_jointScreened hx₀.le).mp hq
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor (by linarith),hp⟩,hs⟩

end MersennePrimes
