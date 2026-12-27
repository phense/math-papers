-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Total
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.Tactic

/-!
# Finite measures for the discrepancy and the rational peaks
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

theorem I_nonneg : 0 ≤ I := integral_nonneg fun _ ↦ fourth_nonneg _

/-- The absolutely continuous measure on the closed interval, extended by zero to ℝ. -/
def source (N : ℕ) : FiniteMeasure ℝ :=
  ⟨(volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (Rat.fareyDiscrepancy N x ^ 4 / (N : ℝ) ^ 3)),
    isFiniteMeasure_withDensity_ofReal ((disc_integrable N 4).div_const _).hasFiniteIntegral⟩

theorem source_integral (N : ℕ) (g : ℝ → ℝ) :
    (∫ x, g x ∂(source N : Measure ℝ)) = mass N g (Icc 0 1) := by
  have hm := (((SecondMoment.measurable_fareyDiscrepancy N).pow_const 4).div_const
    ((N : ℝ)^3)).ennreal_ofReal
  change (∫ x, g x ∂(volume.restrict (Icc (0 : ℝ) 1)).withDensity
    (fun x ↦ ENNReal.ofReal (Rat.fareyDiscrepancy N x ^ 4 / (N : ℝ)^3))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), mass, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  ring

variable {X : Type*} [MeasurableSpace X]

def block (v : ℝ → X) (w : ℝ) (q : ℕ) : Measure X :=
  ENNReal.ofReal (w / (q : ℝ)^5) • ∑ a ∈ residues q, Measure.dirac (v ((a : ℝ) / q))

theorem block_mass (v : ℝ → X) {w : ℝ} (hw : 0 ≤ w) (q : ℕ) :
    block v w q univ = ENNReal.ofReal (w * weight q) := by
  rw [block, smul_apply, smul_eq_mul, sum_apply]
  simp only [Measure.dirac_apply_of_mem (mem_univ _), Finset.sum_const, nsmul_eq_mul,
    mul_one, residues_card]
  rw [weight, show w * ((q.totient : ℝ) / (q : ℝ)^5) = w / (q : ℝ)^5 * q.totient by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

/-- At each reduced a/q with a < q place mass w/q⁵ at its image under v. -/
def peaks (v : ℝ → X) (w : ℝ) (hw : 0 ≤ w) : FiniteMeasure X :=
  ⟨Measure.sum (block v w), ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [block_mass v hw]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun q ↦ mul_nonneg hw (weight_nonneg q))
      (weight_summable.mul_left w)]
    exact ENNReal.ofReal_lt_top⟩⟩

variable [TopologicalSpace X] [OpensMeasurableSpace X] [MeasurableSingletonClass X]

theorem peaks_integral (v : ℝ → X) {w : ℝ} (hw : 0 ≤ w) (g : X →ᵇ ℝ) :
    (∫ x, g x ∂(peaks v w hw : Measure X)) = w * ∑' q, atom (g ∘ v) q := by
  have hi : Integrable g (Measure.sum (block v w)) :=
    g.integrable (peaks v w hw : Measure X)
  change (∫ x, g x ∂Measure.sum (block v w)) = _
  rw [integral_sum_measure hi, ← tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  rw [block, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_finsetSum_measure (s := residues q) (fun a _ ↦ g.integrable (Measure.dirac (v ((a : ℝ) / q))))]
  simp only [integral_dirac, atom, Function.comp_apply]
  ring

end FareyFourthMoment
