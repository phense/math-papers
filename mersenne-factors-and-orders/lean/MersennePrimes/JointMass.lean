module

public import MersennePrimes.JointPairs
public import MersennePrimes.JointCount
public import MersennePrimes.JointMean
import Mathlib.Tactic

/-! Count all small prime divisors with their exponents, allowing several divisors per exponent. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem jointPairs_uniform (hw : WeightedUpper) (hi : SiftEstimate)
    (hh : PrimeHarmonicEstimate) (hd : JointDensity) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, ∀ m : ℕ, 0 < m → (m:ℝ) ≤ jointDepth x →
      ((jointPairs m x).card:ℝ) ≤ L*(x/(log x)^2)*((jointRatio m)^2/m) := by
  obtain ⟨L,hL,h⟩ := jointScreened_uniform hw hi hh hd
  obtain ⟨Y,hY⟩ := eventually_atTop.mp h
  refine ⟨2*L,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop Y,eventually_ge_atTop 2] with x hy hx
  intro m hm hz
  have he := hY _ (hy.trans (jointShift_range hm hx).1) m hm (jointShift_depth hm hx hz).1
  exact (Nat.cast_le.mpr (jointPairs_card hm hx hz)).trans
    (he.trans (jointShift_weight hm hx hL))

theorem jointPairs_mass (hw : WeightedUpper) (hi : SiftEstimate)
    (hh : PrimeHarmonicEstimate) (hd : JointDensity) (ht : JointMean) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, ∀ K : ℕ, 1 ≤ K → (K:ℝ) ≤ jointDepth x →
      ∑ m ∈ Icc 1 K, ((jointPairs m x).card:ℝ) ≤ L*(x/(log x)^2)*(log K+1) := by
  obtain ⟨L,hL,h⟩ := jointPairs_uniform hw hi hh hd
  refine ⟨12*L,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with x he hx
  have hx₀ := zero_lt_one.trans hx
  have hl := log_pos hx
  intro K hk hz
  calc
    _ ≤ ∑ m ∈ Icc 1 K, L*(x/(log x)^2)*((jointRatio m)^2/m) := by
      refine sum_le_sum fun m hm ↦ ?_
      obtain ⟨ha,hb⟩ := mem_Icc.mp hm
      exact he m ha ((Nat.cast_le.mpr hb).trans hz)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (jointMean_inv ht hk)
        (by positivity : 0 ≤ L*(x/(log x)^2))).trans_eq (by ring)

end MersennePrimes
