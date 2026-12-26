module

public import MersennePrimes.JointUnion
public import MersennePrimes.JointMax
public import MersennePrimes.LogCutoffPowers
import Mathlib.Tactic

/-! Rough orders force one of the two residual-index alternatives. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

open scoped Classical

@[expose] def jointRough (x : ℝ) :=
  (orderDyad x).filter (fun q ↦ ∀ l : ℕ, l.Prime → 3 ≤ l → (l:ℝ) ≤ jointDepth x →
    ¬ l ∣ orderOf (2 : ZMod q))

theorem jointRough_cover {x : ℝ} (hx : 2 ≤ x) :
    jointRough x ⊆ jointSmallSet x ∪ jointLargeSet x := by
  intro q hq
  obtain ⟨hp,hr⟩ := mem_filter.mp hq
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ := zero_le_one.trans hx₁
  have hz := (jointDepth_range hx₁).1
  obtain ⟨m,hm,hu,hs,hmax⟩ := joint_max_index (orderCutoff_dvd hx hp).2 hz
  rcases le_or_gt (m:ℝ) (jointDepth x) with h | h
  · refine mem_union_left _ (mem_biUnion.mpr ⟨m,mem_Icc.mpr ⟨hm,Nat.le_floor h⟩,?_⟩)
    obtain ⟨h₁,h₂,h₃⟩ := (mem_orderDyad hx₀).mp hp
    refine (mem_jointScreened hx₀).mpr ⟨h₁,h₂,h₃,hs,?_⟩
    intro l hl
    obtain ⟨ha,hb,hc,_⟩ := (mem_jointScreen (zero_le_one.trans hz)).mp hl
    exact joint_max_avoid hz hm h hs hmax hl (hr l ha hb hc)
  exact mem_union_right _ (mem_biUnion.mpr ⟨m,(mem_jointTail hx₁).mpr ⟨h,hu⟩,
    mem_filter.mpr ⟨hp,hs⟩⟩)

theorem jointRough_bound (hw : WeightedUpper) (hi : SiftEstimate)
    (hh : PrimeHarmonicEstimate) (hd : JointDensity) (ht : JointMean) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      ((jointRough x).card:ℝ) ≤ B*(x/(log x)^2) := by
  obtain ⟨A,hA,h⟩ := jointSmallSet_bound hw hi hh hd ht
  obtain ⟨B,hB,h'⟩ := jointLargeSet_bound hd ht
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [h,h',eventually_ge_atTop 2] with x ha hb hx
  rw [add_mul]
  refine le_trans ?_ (add_le_add ha hb)
  exact_mod_cast (card_le_card (jointRough_cover hx)).trans (card_union_le _ _)

end MersennePrimes
