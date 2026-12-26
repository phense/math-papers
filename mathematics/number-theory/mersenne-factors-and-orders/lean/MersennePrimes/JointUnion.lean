module

public import MersennePrimes.JointRawBound
public import MersennePrimes.JointTail
public import MersennePrimes.JointCount
import Mathlib.Tactic

/-! Both parts of the residual index union save two logarithms. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

open scoped Classical

@[expose] def jointLargeSet (x : ℝ) :=
  (jointTail x).biUnion fun m ↦ splitDyad m x

@[expose] def jointSmallSet (x : ℝ) :=
  (Icc 1 ⌊jointDepth x⌋₊).biUnion fun m ↦ jointScreened m x

theorem jointLargeSet_bound (hd : JointDensity) (ht : JointMean) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      ((jointLargeSet x).card:ℝ) ≤ B*(x/(log x)^2) := by
  obtain ⟨B,hB,h⟩ := jointRaw_uniform hd
  refine ⟨24*B,by positivity,?_⟩
  filter_upwards [h,jointTail_weight ht,eventually_gt_atTop 1,
    jointDepth_atTop.eventually (eventually_ge_atTop 2)] with x he hh hx hz
  have hx₀ := zero_lt_one.trans hx
  have hl := log_pos hx
  apply (mul_le_mul_iff_left₀ hl).mp
  calc
    _ ≤ (∑ m ∈ jointTail x, ((splitDyad m x).card:ℝ))*log x :=
      mul_le_mul_of_nonneg_right (by unfold jointLargeSet; exact_mod_cast card_biUnion_le) hl.le
    _ ≤ ∑ m ∈ jointTail x, B*x*((jointRatio m)^2/(m:ℝ)^2) := by
      rw [sum_mul]
      refine sum_le_sum fun m hm ↦ ?_
      obtain ⟨ha,hb⟩ := (mem_jointTail hx.le).mp hm
      exact he m (by exact_mod_cast hz.trans_lt ha) hb
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ B*x)).trans_eq (by field_simp)

theorem jointSmallSet_bound (hw : WeightedUpper) (hi : SiftEstimate)
    (hh : PrimeHarmonicEstimate) (hd : JointDensity) (ht : JointMean) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      ((jointSmallSet x).card:ℝ) ≤ B*(x/(log x)^2) := by
  obtain ⟨B,hB,h⟩ := jointScreened_uniform hw hi hh hd
  refine ⟨24*B,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with x he hx
  have hx₀ := zero_lt_one.trans hx
  have hl := log_pos hx
  have hz := (jointDepth_range hx.le).1
  have hk := Nat.le_floor (by simpa using hz : ((1:ℕ):ℝ) ≤ jointDepth x)
  calc
    _ ≤ ∑ m ∈ Icc 1 ⌊jointDepth x⌋₊, ((jointScreened m x).card:ℝ) := by
      unfold jointSmallSet
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ m ∈ Icc 1 ⌊jointDepth x⌋₊, B*(x/(log x)^2)*((jointRatio m)^2/(m:ℝ)^2) := by
      refine sum_le_sum fun m hm ↦ ?_
      obtain ⟨ha,hb⟩ := mem_Icc.mp hm
      exact he m ha ((Nat.le_floor_iff (zero_le_one.trans hz)).mp hb)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (jointMean_square ht hk)
        (by positivity : 0 ≤ B*(x/(log x)^2))).trans_eq (by ring)

end MersennePrimes
