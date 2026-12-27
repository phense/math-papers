-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Measures
import Mathlib.Tactic

/-!
# Weak convergence in the topology on finite measures
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction

def intervalTarget : FiniteMeasure ℝ :=
  peaks id I I_nonneg + peaks (fun x ↦ 1-x) I I_nonneg

abbrev Circle := AddCircle (1 : ℝ)
def quotient (x : ℝ) : Circle := x
def circleSource (N : ℕ) : FiniteMeasure Circle := (source N).map quotient
def circleTarget : FiniteMeasure Circle := peaks quotient (2 * I) (mul_nonneg (by norm_num) I_nonneg)

theorem intervalTarget_integral (g : ℝ →ᵇ ℝ) :
    (∫ x, g x ∂(intervalTarget : Measure ℝ)) = I * ∑' q, pair g q := by
  have hc : Continuous (fun x : ℝ ↦ 1-x) := continuous_const.sub continuous_id
  rw [intervalTarget, FiniteMeasure.toMeasure_add,
    integral_add_measure (g.integrable _) (g.integrable _), peaks_integral, peaks_integral,
    ← mul_add, ← (atom_summable (g.continuous.comp continuous_id).continuousOn).tsum_add
      (atom_summable (g.continuous.comp hc).continuousOn)]
  congr 1
  apply tsum_congr
  intro q
  simp only [atom, Function.comp_apply, id_eq, pair, Finset.sum_add_distrib, add_div]

theorem weak_interval_of_cancellation (hcanc : Cancellation) :
    Tendsto source atTop (𝓝 intervalTarget) := by
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g ↦ ?_
  simp only [source_integral, intervalTarget_integral]
  exact paired_limit_of_cancellation hcanc g.continuous.continuousOn

theorem weak_interval_of_rh (rh : RiemannHypothesis) :
    Tendsto source atTop (𝓝 intervalTarget) :=
  weak_interval_of_cancellation (cancellation_of_rh rh)

theorem continuous_quotient : Continuous quotient := AddCircle.continuous_mk' (1 : ℝ)

theorem quotient_endpoints : quotient 0 = quotient 1 := by
  unfold quotient
  rw [AddCircle.coe_zero, AddCircle.coe_period]

theorem circleSource_integral (N : ℕ) (g : Circle →ᵇ ℝ) :
    (∫ x, g x ∂(circleSource N : Measure Circle)) = mass N (g ∘ quotient) (Icc 0 1) := by
  rw [circleSource, FiniteMeasure.toMeasure_map,
    integral_map_of_stronglyMeasurable continuous_quotient.measurable g.continuous.stronglyMeasurable,
    source_integral]
  rfl

theorem circleTarget_integral (g : Circle →ᵇ ℝ) :
    (∫ x, g x ∂(circleTarget : Measure Circle)) = 2 * I * ∑' q, atom (g ∘ quotient) q :=
  peaks_integral _ _ _

/-- Weak convergence on ℝ/ℤ in Mathlib's finite-measure topology. -/
theorem weak_circle_of_cancellation (hcanc : Cancellation) :
    Tendsto circleSource atTop (𝓝 circleTarget) := by
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g ↦ ?_
  simp only [circleSource_integral, circleTarget_integral]
  exact circle_limit_of_cancellation hcanc (g.continuous.comp continuous_quotient).continuousOn
    (congrArg g quotient_endpoints)

theorem weak_circle_of_rh (rh : RiemannHypothesis) :
    Tendsto circleSource atTop (𝓝 circleTarget) :=
  weak_circle_of_cancellation (cancellation_of_rh rh)

end FareyFourthMoment
