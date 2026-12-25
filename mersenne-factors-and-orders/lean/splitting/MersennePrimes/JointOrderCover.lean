module

public import MersennePrimes.JointRough
public import MersennePrimes.JointPowers
import Mathlib.Tactic

/-! The total error on passing from rough orders to orders with at most one distinct prime factor. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

open scoped Classical

theorem jointOrder_cover {x : ℝ} (hx : 2 ≤ x) :
    powerOrderDyad x ⊆ jointRough x ∪ lowOrderUnion ⌊(jointDepth x)^2⌋₊ ∪ jointPowers x := by
  intro q hq
  obtain ⟨hp,hu⟩ := mem_filter.mp hq
  rcases le_or_gt (orderOf (2 : ZMod q)) ⌊(jointDepth x)^2⌋₊ with h | h
  · have hh := ((mem_orderDyad (by linarith : 0 ≤ x)).mp hp).1
    exact mem_union_left _ (mem_union_right _
      (mem_lowOrderUnion hh (orderCutoff_dvd hx hp).1 h))
  by_cases hr : q ∈ jointRough x
  · exact mem_union_left _ (mem_union_left _ hr)
  rw [jointRough,mem_filter, and_iff_right hp] at hr
  push Not at hr
  obtain ⟨l,hl,_,hv,hd⟩ := hr
  exact mem_union_right _ (jointPowers_mem hx hp hl hv hd hu h)

theorem jointOrder_small {x : ℝ} (hx : 1 ≤ x) :
    ((lowOrderUnion ⌊(jointDepth x)^2⌋₊).card:ℝ) ≤ x/jointDepth x := by
  have hx₀ := zero_lt_one.trans_le hx
  have hz := zero_lt_one.trans_le (jointDepth_range hx).1
  refine (lowOrderUnion_real (sq_nonneg _)).trans ?_
  rw [le_div_iff₀ hz]
  calc
    _ = (jointDepth x)^5 := by ring
    _ ≤ _ := by
      rw [jointDepth,← Real.rpow_mul_natCast hx₀.le]
      exact rpow_le_self_of_one_le hx (by norm_num [jointSlice,jointLoss])

theorem jointOrder_error {x : ℝ} (hx : 2 ≤ x) :
    ((powerOrderDyad x).card:ℝ) ≤ ((jointRough x).card:ℝ) + 3*x/jointDepth x := by
  have hx₁ : 1 ≤ x := by linarith
  have hh := (card_le_card (jointOrder_cover hx)).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have he := (Nat.cast_le (α := ℝ)).mpr hh
  rw [Nat.cast_add,Nat.cast_add] at he
  refine he.trans ?_
  exact (add_le_add (add_le_add le_rfl (jointOrder_small hx₁))
    (jointPowers_bound hx₁)).trans_eq (by ring)

end MersennePrimes
