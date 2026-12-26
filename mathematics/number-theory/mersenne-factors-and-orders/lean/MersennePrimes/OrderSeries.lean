module

public import MersennePrimes.OrderDyadBound
public import MersennePrimes.OrderDyadSeries
import Mathlib.Tactic

/-! A convergent generating function with a logarithmic moment. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

@[expose] def primeOrderCost (b s : ℝ) (q : ℕ) :=
  if q.Prime then (log q)^b/q*orderDiscount s q else 0

theorem orderDiscount_nonneg {s : ℝ} (hs : 0 ≤ s) (q : ℕ) : 0 ≤ orderDiscount s q :=
  pow_nonneg hs _

theorem primeOrderCost_nonneg {s : ℝ} (hs : 0 ≤ s) (b : ℝ) (q : ℕ) :
    0 ≤ primeOrderCost b s q := by
  by_cases h : q.Prime
  · rw [primeOrderCost,ite_eq_left h]
    have := log_pos (by exact_mod_cast h.one_lt : 1 < (q:ℝ))
    exact mul_nonneg (by positivity) (orderDiscount_nonneg hs q)
  simp [primeOrderCost,h]

theorem orderDyad_cost_le {X s b : ℝ} (hx : 2 ≤ X) (hs : 0 ≤ s) (hb : 0 ≤ b) :
    ∑ q ∈ orderDyad X, ((log q)^b/q*orderDiscount s q) ≤
      ((2*log X)^b/X) * ∑ q ∈ orderDyad X, orderDiscount s q := by
  have hx0 : 0 < X := by linarith
  have hl := log_pos (show 1 < X by linarith)
  rw [mul_sum]
  refine sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right ?_ (orderDiscount_nonneg hs q)
  obtain ⟨hp,hq',hu⟩ := (mem_orderDyad hx0.le).mp hq
  have hq0 := hx0.trans hq'
  have hu' := log_le_log hq0 hu
  rw [log_mul (by norm_num) hx0.ne'] at hu'
  have hq1 := log_nonneg (by exact_mod_cast hp.one_le : 1 ≤ (q:ℝ))
  have hu'' : log q ≤ 2*log X := by linarith [log_le_log (by norm_num) hx]
  exact (div_le_div_of_nonneg_right (rpow_le_rpow hq1 hu'' hb) hq0.le).trans
    (div_le_div_of_nonneg_left (by positivity) hx0 hq'.le)

theorem orderDiscount_series {R : ℝ} (hi : SplittingEstimate R) (hf : SiftEstimate)
    (hh : PrimeHarmonicEstimate) {b s : ℝ} (hs : 0 ≤ s) (hs' : s < 1)
    (hb : 0 ≤ b) (hu : b < (1-s)*R) :
    Summable (primeOrderCost b s) := by
  obtain ⟨a,ha,ha',h⟩ := orderDiscount_select hb hs' hu
  let d := (1-s)*(R-2*a)
  obtain ⟨K,hK,he⟩ := orderDiscount_dyad hi hf hh ha ha' hs hs'.le
  apply orderDyad_summable (f := fun q ↦ (log q)^b/q*orderDiscount s q)
    (d := 1+d-b) (K := K*2^b) _ (by unfold d; linarith)
  · filter_upwards [he,eventually_ge_atTop 2] with X ht hx
    have hx0 : 0 < X := by linarith
    have hl := log_pos (show 1 < X by linarith)
    refine (orderDyad_cost_le hx hs hb).trans ((mul_le_mul_of_nonneg_left ht
      (by positivity : 0 ≤ (2*log X)^b/X)).trans_eq ?_)
    rw [Real.mul_rpow (by norm_num) hl.le,Real.rpow_sub hl,
      Real.rpow_add hl,Real.rpow_one,Real.rpow_neg hl.le]
    unfold d
    field_simp
  · intro q hq
    simpa [primeOrderCost,hq] using primeOrderCost_nonneg hs b q

end MersennePrimes
