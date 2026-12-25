module

public import MersennePrimes.LogCutoff
import Mathlib.Tactic

/-! Total cost of the splitting exceptions for all primes in the enlarged range. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem cutoffPrimes_main :
    ∀ᶠ X : ℝ in atTop, ∑ l ∈ cutoffPrimes X, X/((l:ℝ)*(l-1:ℝ)*log X) ≤ X/(log X)^2 := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1] with X hl hx
  have hp := log_pos hx
  have he : log X ≤ (⌊2*log X⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (2*log X)]
  have hn := Nat.cast_pos (α := ℝ) |>.mp (hp.trans_le he)
  have hh := splitCost_tail hn (cutoffPrimes X) fun l h ↦
    (Nat.floor_lt (by positivity)).mpr ((mem_cutoffPrimes hx).mp h).2.1
  have hx0 := zero_lt_one.trans hx
  calc
    _ = X/log X * ∑ l ∈ cutoffPrimes X, 1/((l:ℝ)*(l-1:ℝ)) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ ↦ by simp only [div_eq_mul_inv,mul_inv]; ring
    _ ≤ X/log X*(1/log X) := mul_le_mul_of_nonneg_left
      (hh.trans (one_div_le_one_div_of_le hp he)) (by positivity)
    _ = _ := by field_simp

theorem cutoffPrimes_error :
    ∀ᶠ X : ℝ in atTop, X^cutoffPower*X^(1-(1/1000000:ℝ)) ≤ X/(log X)^2 := by
  have hh := (isLittleO_log_rpow_rpow_atTop 2 cutoffPower_range.1).bound zero_lt_one
  filter_upwards [hh,eventually_gt_atTop 1] with X he hx
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  rw [one_mul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    Real.rpow_two] at he
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ X^cutoffPower*X^(1-(1/1000000:ℝ))*X^cutoffPower := by gcongr
    _ = _ := by
      rw [← Real.rpow_add hx0,← Real.rpow_add hx0]
      norm_num [cutoffPower]

theorem cutoffPrimes_split (hi : SplittingEstimate 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∑ l ∈ cutoffPrimes X, ((splitDyad l X).card:ℝ) ≤ C*(X/(log X)^2) := by
  obtain ⟨_,_,C,hC,N,hN⟩ := hi
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hN,tendsto_log_atTop.eventually (eventually_ge_atTop (N:ℝ)),
    cutoffPrimes_main,cutoffPrimes_error,eventually_gt_atTop 1] with X he hn hb hr hx
  have hx0 := zero_lt_one.trans hx
  calc
    _ ≤ ∑ l ∈ cutoffPrimes X, C*(X/((l:ℝ)*(l-1:ℝ)*log X)+X^(1-(1/1000000:ℝ))) := by
      refine sum_le_sum fun l hl ↦ ?_
      obtain ⟨hp,hlo,hhi⟩ := (mem_cutoffPrimes hx).mp hl
      apply he l hp (by exact_mod_cast (show (N:ℝ) ≤ l by linarith [log_pos hx]))
      rw [testLimit,Real.rpow_one,exp_log hx0]
      exact hhi.trans (Real.rpow_le_self_of_one_le hx.le (by norm_num [cutoffPower]))
    _ ≤ C*(X/(log X)^2+X/(log X)^2) := by
      rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add hb
        ((mul_le_mul_of_nonneg_right (cutoffPrimes_card hx) (by positivity)).trans hr)) hC.le
    _ = _ := by ring

end MersennePrimes
