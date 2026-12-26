module

public import SignedAbelRemainder.Observables
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # Limiting probabilities via bounded continuous tests -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- Weak limiting law for uniform logarithmic time. -/
def HasLogLaw (X : ℝ → E) (ν : Measure E) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ g : BoundedContinuousFunction E ℝ,
    Tendsto (timeMean (g ∘ X)) atTop (𝓝 (∫ y, g y ∂ν))

def law (F : K → E) : Measure E := haarK.map F

variable {F : K → E} {X : ℝ → E}

theorem law_probability (hc : Continuous F) : IsProbabilityMeasure (law F) :=
  (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).mpr phaseProbability

theorem law_integral (hc : Continuous F) {g : E → ℝ} (hg : Continuous g) :
    (∫ y, g y ∂law F) = ∫ z, g (F z) ∂haarK :=
  integral_map hc.measurable.aemeasurable hg.aestronglyMeasurable

theorem HasLogLaw.unique {μ ν : Measure E} (hμ : HasLogLaw X μ) (hν : HasLogLaw X ν) :
    μ = ν := by
  let _ := hμ.1
  let _ := hν.1
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦
    tendsto_nhds_unique (hμ.2 g) (hν.2 g)

theorem log_law_iff (hc : Continuous F)
    (hx : ∀ U ≥ b, ContinuousOn X (Icc b U))
    (ht : Tendsto (fun u ↦ X u - F (orbit u)) atTop (𝓝 0)) (ν : Measure E) :
    HasLogLaw X ν ↔ ν = law F := by
  have h : HasLogLaw X (law F) := by
    refine ⟨law_probability hc,fun g ↦ ?_⟩
    rw [law_integral hc g.continuous]
    exact perturbed_mean hc hx ht g.continuous
  exact ⟨fun hν ↦ hν.unique h,fun he ↦ he.symm ▸ h⟩

/-- The two variables use one common phase. -/
def pair (z : K) : ℝ × ℝ := (-wave 1 z, 2 * wave 2 z)

lemma pair_cont (rh : RiemannHypothesis) : Continuous pair :=
  (wave_cont rh 1).neg.prodMk (continuous_const.mul (wave_cont rh 2))

def pairPath (r c u : ℝ) : ℝ × ℝ := (R r c 2 u,R r c 4 u)

lemma pair_approx (rh : RiemannHypothesis) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    Tendsto (fun u ↦ pairPath r c u - pair (orbit u)) atTop (𝓝 0) := by
  have h2 := profile_limit rh hr c (show 2 ≤ 2 by decide)
  have h4 := profile_limit rh hr c (show 2 ≤ 4 by decide)
  have h := h2.prodMk_nhds h4
  simp_rw [← observable_orbit,observable_two,observable_four] at h
  exact h

/-- The unique joint law of R₂ and R₄ for the original signed error. -/
theorem pair_law (rh : RiemannHypothesis) (ν : Measure (ℝ × ℝ)) :
    HasLogLaw (pairPath 2 (2/b)) ν ↔ ν = law pair :=
  log_law_iff (pair_cont rh) (fun _ hu ↦ (R_cont rh _ _ 2 hu).prodMk (R_cont rh _ _ 4 hu))
    (pair_approx rh (by norm_num) _) ν

end
end MathPapers.SignedAbel
