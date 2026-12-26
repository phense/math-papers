module

public import MersennePrimes.JointScreened
import Mathlib.Tactic

/-! The two indices for which the analytic cyclotomic modulus could be too small. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem jointScreened_unit {m : ℕ} (hm : 0 < m) (hm₂ : m ≤ 2) :
    jointRatio m ≤ 4*((jointRatio m)^2/(m:ℝ)^2) := by
  have hr := jointRatio_pos hm
  have hp := zero_lt_one.trans_le hr
  have h₂ : (m:ℝ) ≤ 2 := by exact_mod_cast hm₂
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have he : (m:ℝ)^2 ≤ 4 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  exact (mul_le_mul_of_nonneg_left he hp.le).trans (by nlinarith)

open scoped Classical in
theorem jointScreened_small (hi : SiftEstimate) (hh : PrimeHarmonicEstimate) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, ∀ m : ℕ, 0 < m → m ≤ 2 →
      ((jointScreened m x).card:ℝ) ≤ L*(x/(log x)^2)*((jointRatio m)^2/(m:ℝ)^2) := by
  obtain ⟨A,B,hA,hB,hs⟩ := hi
  obtain ⟨C,hC,hp⟩ := jointDepth_product hh
  refine ⟨4*(A*C+B),by positivity,?_⟩
  filter_upwards [hp,hs,eventually_gt_atTop 1] with x hu he hx
  intro m hm hm₂
  have hx₀ := zero_lt_one.trans hx
  have hl := log_pos hx
  have hr := jointRatio_pos hm
  have hr₀ := zero_lt_one.trans_le hr
  have h := jointScreened_unit hm hm₂
  have hz := jointDepth_range hx.le
  let S := jointScreen m (jointDepth x)
  have hc : jointScreened m x ⊆ missedDivisors (orderDyad x) S := by
    intro q hq
    obtain ⟨ht,hs'⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1,hs'⟩
  have hi' (l : ℕ) (hl : l ∈ S) : l.Prime ∧ 3 ≤ l ∧ (l:ℝ) ≤ x^(1/50:ℝ) := by
    obtain ⟨ha,hb,hc,_⟩ := (mem_jointScreen (zero_le_one.trans hz.1)).mp hl
    exact ⟨ha,hb,hc.trans hz.2.1⟩
  have hg := (jointScreen_product hm (jointDepth x)).trans
    (mul_le_mul_of_nonneg_right hu hr₀.le)
  calc
    _ ≤ ((missedDivisors (orderDyad x) S).card:ℝ) := by exact_mod_cast card_le_card hc
    _ ≤ _ := he S hi'
    _ ≤ A*(x/log x)*(C/log x*jointRatio m)+B*(x/(log x)^2)*jointRatio m :=
      add_le_add (mul_le_mul_of_nonneg_left hg (by positivity))
        (le_mul_of_one_le_right (by positivity) hr)
    _ = (A*C+B)*(x/(log x)^2)*jointRatio m := by ring
    _ ≤ (A*C+B)*(x/(log x)^2)*(4*((jointRatio m)^2/(m:ℝ)^2)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

end MersennePrimes
