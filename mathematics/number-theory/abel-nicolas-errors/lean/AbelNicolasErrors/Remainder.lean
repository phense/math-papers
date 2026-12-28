-- SPDX-License-Identifier: CC-BY-4.0
module

public import AbelNicolasErrors.Tail
import PaperLib.NumberTheory.PrimeCounting.ModifiedMertens.SchoenfeldTheta
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Quantitative removal of the product and logarithm corrections -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval ComplexConjugate
namespace MathPapers.AbelNicolas
noncomputable section

open SignedAbel
open PaperLib.EulerProduct

private lemma concavity_bound {x : ℝ} (hx : 3 ≤ x) (hl : 4 ≤ log x)
    (ht : |Chebyshev.theta x - x| ≤ √x * log x ^ 2)
    (hs : √x * log x ^ 2 ≤ x/2) :
    (Chebyshev.theta x - x) / (x * log x) -
      (log (log (Chebyshev.theta x)) - log (log x)) ≤ 8 * log x ^ 3 / x := by
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < log x := by linarith
  have hmin : x/2 ≤ min x (Chebyshev.theta x) :=
    le_min (by linarith) (by linarith [(abs_le.mp ht).1])
  have hmax : max x (Chebyshev.theta x) ≤ 2*x :=
    max_le (by linarith) (by linarith [(abs_le.mp ht).2])
  have hlogmin : log x/2 ≤ log (min x (Chebyshev.theta x)) := by
    have h := log_le_log (by positivity) hmin
    rw [log_div hx0.ne' two_ne_zero] at h
    linarith [log_two_lt_d9]
  have hlogmax : log (max x (Chebyshev.theta x)) + 1 ≤ 2*log x := by
    have h := log_le_log (hx0.trans_le (le_max_left _ _)) hmax
    rw [log_mul two_ne_zero hx0.ne'] at h
    linarith [log_two_lt_d9]
  have hden : 1/4 * x^2 * log x ^ 2 ≤
      (x*log x) * (min x (Chebyshev.theta x) * log (min x (Chebyshev.theta x))) := by
    have hm := mul_le_mul hmin hlogmin (by positivity) (by linarith)
    linarith [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ x*log x)]
  have hsquare : (Chebyshev.theta x - x)^2 ≤ x * log x ^ 4 := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans_eq ?_
    rw [mul_pow,sq_sqrt hx0.le]
    ring
  have hnum := mul_le_mul hsquare hlogmax
    (by linarith [log_pos (show 1 < max x (Chebyshev.theta x) by
      linarith [le_max_left x (Chebyshev.theta x)])]) (by positivity)
  refine (concavity_error_le_general (by linarith)
    (PaperLib.Chebyshev.one_lt_theta_of_three_le hx)).trans ?_
  exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq (by field_simp; ring)

lemma modified_tail_bound (rh : RiemannHypothesis) :
    ∀ᶠ u in atTop, |modifiedMertensRem (exp u) + mertensThetaTail (exp u)| ≤
      8 * u^3 / exp u := by
  obtain ⟨x₀,_,h₀⟩ :=
    PaperLib.Chebyshev.exists_abs_theta_sub_lt_sqrt_mul_log_sq_div_eight_pi_of_rh rh
  have hlim : Tendsto (fun u : ℝ ↦ exp (u/2) / u^2) atTop atTop := by
    have h := tendsto_exp_mul_div_rpow_atTop 2 (1/2) (by norm_num)
    simpa only [one_div,mul_comm (2:ℝ)⁻¹,← div_eq_mul_inv,rpow_two] using h
  filter_upwards [eventually_ge_atTop (4:ℝ),hlim.eventually (eventually_ge_atTop 2),
    tendsto_exp_atTop.eventually (eventually_gt_atTop x₀)] with u hu he hx
  have hp : 0 < u := by linarith
  have hx3 : 3 ≤ exp u := by linarith [add_one_le_exp u]
  have hl : 4 ≤ log (exp u) := by rwa [log_exp]
  have ht := (h₀ _ hx).le.trans
    (div_le_self (by positivity) (by linarith [Real.pi_gt_three]))
  have hs : √(exp u) * log (exp u)^2 ≤ exp u / 2 := by
    rw [← exp_half,log_exp]
    have h := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp he)
      (exp_pos (u/2)).le
    linarith [exp_split u]
  have hc := concavity_bound hx3 hl ht hs
  rw [log_exp] at hc
  have hd := tsum_primeLogDefect_gt_le (exp_lt_exp.mpr (show 1 < u by linarith))
  rw [log_exp] at hd
  have hw : 8 * log 4 / (exp u * u) ≤ 8 * u^3 / exp u := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hl4 : log 4 ≤ u^4 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hu 4
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
    linarith [mul_le_mul_of_nonneg_left hl4 (exp_pos u).le]
  have hc0 := concavity_error_nonneg hx3
  rw [log_exp] at hc0
  rw [modifiedMertensRem_eq_neg_mertensThetaTail_sub_add hx3,log_exp,abs_le]
  constructor <;> linarith [tsum_primeLogDefect_gt_nonneg (exp u)]

/-- Arithmetic transfer with the exact weight, before replacing it by 1. -/
theorem weighted_bound (rh : RiemannHypothesis) :
    ∀ᶠ u in atTop, |Y u - weightedX u| ≤ 8 * u^4 * exp (-(u/2)) := by
  filter_upwards [modified_tail_bound rh,eventually_gt_atTop b] with u ht hb
  have hu := b_pos.trans hb
  rw [weighted_identity rh hb,abs_mul,abs_of_pos (by positivity : 0 < exp (u/2)*u)]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ exp (u/2)*u)).trans_eq ?_
  rw [exp_split u,exp_neg]
  field_simp

theorem weighted_rate (rh : RiemannHypothesis) :
    (fun u ↦ Y u - weightedX u) =O[atTop] (fun u : ℝ ↦ u^4 * exp (-(u/2))) := by
  refine IsBigO.of_bound 8 ?_
  filter_upwards [weighted_bound rh] with u hu
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity : 0 ≤ u^4 * exp (-(u/2))),← mul_assoc]
  exact hu

end
end MathPapers.AbelNicolas
