module

public import MersennePrimes.ReciprocalCorrection
public import MersennePrimes.ResidueScale
public import MersennePrimes.PrimeRecipLimit
import Mathlib.Tactic

/-! Discharge both elementary analytic inputs from the pinned prime estimates. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem primeHarmonic_pinned : PrimeHarmonicEstimate := by
  refine ⟨EulerProduct.meisselMertensConstant,?_⟩
  have he := EulerProduct.tendsto_mertensSecondSum_sub_log_log
  filter_upwards [he.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with y hy
  simp only [Real.dist_eq,EulerProduct.mertensSecondSum_eq] at hy
  exact hy.le

theorem missedDivisors_subset (X : ℝ) (S : Finset ℕ) :
    missedDivisors (orderDyad X) S ⊆ avoidClass (2*X) S 1 := by
  intro q hq
  obtain ⟨hq,he⟩ := mem_filter.mp hq
  have hp := (mem_filter.mp hq).1
  refine mem_filter.mpr ⟨hp,fun l hl h ↦ he l hl ?_⟩
  exact (Nat.modEq_iff_dvd' (Nat.mem_primesLE.mp hp).2.one_le).mp (Nat.ModEq.symm h)

theorem siftEstimate_pinned : SiftEstimate := by
  obtain ⟨A,B,hA,hB,h⟩ := avoidClass_uniform
  refine ⟨2*A*exp 1,2*B,by positivity,by positivity,?_⟩
  have ht : Tendsto (fun X : ℝ ↦ 2*X) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually h,eventually_gt_atTop 1] with X he hx
  intro S hs
  have hx0 := zero_lt_one.trans hx
  have hp := log_pos hx
  have hx' : X ≤ 2*X := by linarith
  have hlog := log_le_log hx0 hx'
  have hu : X^(1/50:ℝ) ≤ (2*X)^(1/4:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (1:ℝ)/50 ≤ 1/4)).trans (Real.rpow_le_rpow hx0.le hx' (by norm_num))
  have hh := he S (fun l h ↦ ⟨(hs l h).1,(hs l h).2.1,(hs l h).2.2.trans hu⟩) 1
    (Nat.coprime_one_left _)
  have hc := reciprocal_product_lower (S := S) fun l h ↦ (hs l h).1.one_lt
  refine (Nat.cast_le.mpr (card_le_card (missedDivisors_subset X S))).trans (hh.trans ?_)
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left hc
      (mul_nonneg hA.le (div_nonneg (by positivity) (hp.le.trans hlog)))).trans ?_
    have ht' := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*X) hp hlog
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht' hA.le)
      ((exp_pos _).le.trans hc)).trans_eq (by ring)
  · have ht' := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*X)
      (by positivity : 0 < (log X)^2) (pow_le_pow_left₀ hp.le hlog 2)
    exact (mul_le_mul_of_nonneg_left ht' hB.le).trans_eq (by ring)

end MersennePrimes
