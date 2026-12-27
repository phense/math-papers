-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Tail
public import PaperLib.NumberTheory.LSeries.Classical
import Mathlib.Tactic

/-!
# Evaluation of the full mass

The identity in ℂ gives the real value and also certifies that the quotient is real.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter Topology MeasureTheory Set

theorem weight_zeta :
    ((∑' q, weight q : ℝ) : ℂ) = riemannZeta 4 / riemannZeta 5 := by
  have he := ArithmeticFunction.LSeries_totient (s := 5) (by norm_num)
  rw [show (5 : ℂ) - 1 = 4 by norm_num] at he
  rw [← he, Complex.ofReal_tsum, LSeries]
  apply tsum_congr
  intro q
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [weight, LSeries.term_def]
  · have hc : (q : ℂ) ^ (5 : ℂ) = (q : ℂ)^5 := by
      simpa only [Nat.cast_ofNat] using Complex.cpow_natCast (q : ℂ) 5
    simp [weight, hq.ne', hc, ArithmeticFunction.totient_apply]

def C₄ : ℝ := 2 * I * (riemannZeta 4 / riemannZeta 5).re

theorem total_eq : C₄ = 2 * I * ∑' q, weight q := by
  rw [C₄, ← weight_zeta, Complex.ofReal_re]

theorem total_pos_of_cancellation (hcanc : Cancellation) : 0 < C₄ := by
  rw [total_eq]
  exact mul_pos (mul_pos (by norm_num) (profile_pos_of_cancellation hcanc))
    (weight_summable.tsum_pos weight_nonneg 1 (weight_pos (by decide)))

theorem total_pos_of_rh (rh : RiemannHypothesis) : 0 < C₄ :=
  total_pos_of_cancellation (cancellation_of_rh rh)

theorem total_limit_of_cancellation (hcanc : Cancellation) :
    Tendsto (fun N : ℕ ↦ (∫ x in Icc (0 : ℝ) 1, Rat.fareyDiscrepancy N x ^ 4) / (N : ℝ)^3)
      atTop (𝓝 C₄) := by
  rw [total_eq]
  exact constant_limit_of_cancellation hcanc

theorem total_limit_of_rh (rh : RiemannHypothesis) :
    Tendsto (fun N : ℕ ↦ (∫ x in Icc (0 : ℝ) 1, Rat.fareyDiscrepancy N x ^ 4) / (N : ℝ)^3)
      atTop (𝓝 C₄) :=
  total_limit_of_cancellation (cancellation_of_rh rh)

end FareyFourthMoment
