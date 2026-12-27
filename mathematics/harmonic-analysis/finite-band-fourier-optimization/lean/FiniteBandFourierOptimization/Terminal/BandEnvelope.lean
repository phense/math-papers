-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.BandEnvelope. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Contacts.CommonGrid

/-!
# A differentiable value function without choosing a unique atomic law
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {ν μ : Measure ℝ} {a s T U : ℝ}

/-- Select any minimizer. Neither the value nor its terminal modulus depends
on this choice at positive bandwidth. -/
def selected (T : ℝ) : Measure ℝ := Classical.choose (unit_exists T)

theorem selected_solves (T : ℝ) : Solves (selected T) 1 T :=
  Classical.choose_spec (unit_exists T)

def relativeValue (T : ℝ) := shortCost (selected T) T - shortCost (Measure.dirac 0) T

def terminal (T : ℝ) := ‖charFun (selected T) T‖

theorem Solves.relative (hn : Solves ν 1 T) :
    relativeValue T = shortCost ν T - shortCost (Measure.dirac 0) T := by
  have hs := selected_solves T
  exact congrArg (· - shortCost (Measure.dirac 0) T) <|
    (hs.least hn.law).antisymm (hn.least hs.law)

theorem Solves.terminal_eq (hn : Solves ν 1 T) (ht : 0 < T) :
    terminal T = ‖charFun ν T‖ :=
  (shared_data (selected_solves T) hn one_pos ht).2

theorem Solves.relative_mean (hn : Solves ν a T) (ha : 0 < a) :
    relativeValue (a*T) = shortCost ν T - shortCost (Measure.dirac 0) T := by
  have he := scale_difference hn.law (point_law (a:=0) le_rfl) (inv_pos.mpr ha) T
  rw [div_inv_eq_mul,mul_comm T,show dilate a⁻¹ (Measure.dirac 0) = Measure.dirac 0
    by simp [dilate]] at he
  exact (hn.normalize ha).relative.trans he

/-- All the price lines are supports of the very same function of bandwidth. -/
theorem affine_bound (ht : 0 < T) (hu : 0 < U) :
    relativeValue T + (U-T) * ((terminal T-1)/T) ≤ relativeValue U := by
  obtain ⟨L,hL⟩ := (selected_solves T).priced ht
  obtain ⟨ν,hν⟩ := exists_solution (div_pos hu ht) T
  have he := hν.relative_mean (div_pos hu ht)
  rw [div_mul_cancel₀ _ ht.ne'] at he
  have hb : (U-T) * ((terminal T-1)/T) = -L * (U/T-1) := by
    rw [hL.balance,terminal]
    field_simp
    ring
  rw [he,hb,relativeValue]
  linarith only [hL.global hν.law]

theorem trial_integral (hn : LawAt ν 1) (ht : 0 < T) :
    relativeValue T ≤ ∫ t in (0:ℝ)..T, lossFromPoint ν t := by
  rw [intervalIntegral.integral_of_le ht.le,(point_difference hn T).2]
  exact sub_le_sub ((selected_solves T).least hn) le_rfl

theorem Solves.trial_exact (hn : Solves ν 1 T) (ht : 0 < T) :
    relativeValue T = ∫ t in (0:ℝ)..T, lossFromPoint ν t := by
  rw [intervalIntegral.integral_of_le ht.le,(point_difference hn.law T).2,hn.relative]

theorem trial_derivative (hn : LawAt ν 1) (ht : 0 < T) :
    HasDerivAt (fun z ↦ ∫ t in (0:ℝ)..z, lossFromPoint ν t) (lossFromPoint ν T) T := by
  have := hn.1
  have hc : ContinuousAt (lossFromPoint ν) T :=
    (continuous_charFun.norm.continuousAt.sub continuousAt_const).div continuousAt_id ht.ne'
  have hj : Measurable (lossFromPoint ν) := by unfold lossFromPoint;fun_prop
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
    (point_difference hn T).1
  exact intervalIntegral.integral_hasDerivAt_right hi
    hj.stronglyMeasurable.stronglyMeasurableAtFilter hc

theorem relative_derivative (ht : 0 < T) :
    HasDerivAt relativeValue ((terminal T-1)/T) T := by
  have hn := selected_solves T
  have hd : HasDerivAt (fun z ↦ ∫ t in (0:ℝ)..z, lossFromPoint (selected T) t)
      ((terminal T-1)/T) T := trial_derivative hn.law ht
  apply HasDerivAt.of_isLittleO
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [lt_mem_nhds ht,hd.isLittleO.bound hc] with U hu h
  refine le_trans ?_ h
  simp only [smul_eq_mul,Real.norm_eq_abs]
  rw [abs_of_nonneg (by linarith only [affine_bound ht hu] :
    0 ≤ relativeValue U-relativeValue T-(U-T)*((terminal T-1)/T))]
  refine le_trans ?_ (le_abs_self _)
  rw [hn.trial_exact ht]
  exact sub_le_sub (sub_le_sub (trial_integral hn.law hu) le_rfl) le_rfl

theorem adjusted_derivative (ht : 0 < T) :
    HasDerivAt (fun t ↦ relativeValue t + log t) (terminal T/T) T := by
  convert (relative_derivative ht).add (Real.hasDerivAt_log ht.ne') using 1
  field_simp
  ring

end Cutoff

end MathPapers.FiniteBandFourierOptimization
