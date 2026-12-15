module

public import OneSidedSmoothing.TrialResponse

/-!
# Feasible paths give upper bounds in the response problem
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {p v : ℝ → ℝ} {M b c : ℝ} {q : ℝ → ℝ → ℝ}

def Feasible (p v : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (M : ℝ) :=
  ∀ᶠ L : ℝ in atTop, Window (q L) ∧ first (q L) = first (smooth p) ∧
    Test (amplitude (law (q L))) M ∧ ∀ t, 0 < t → Mode p (law (q L)) L v t

theorem Feasible.converges (h : Feasible p v q M) (hp : Best p) (hv : Direction v) :
    Tendsto (fun L ↦ L*shapeChange p L (law (q L))) atTop (𝓝 (Q p v+ell p v)) := by
  have he : (∫ t in Ioi 0, changeFee p v t) = Q p v+ell p v :=
    integral_add (hv.finite hp) (hv.forcing_integrable hp.1)
  rw [← he]
  have hl : Tendsto (fun L ↦ ∫ t in Ioi 0, trialFee p (law (q L)) L t)
      atTop (𝓝 (∫ t in Ioi 0, changeFee p v t)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hv.major ?_
    · filter_upwards [h] with L hh
      exact (trial_integral hp hh.1 hh.2.1 hh.2.2.1 L).1.aestronglyMeasurable
    · filter_upwards [h] with L hh
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hh.2.2.2 t ht).trial_bound hp ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact trial_limit (ν := fun L ↦ law (q L)) hp ht (h.mono fun _ hh ↦ hh.2.2.2 _ ht)
  refine hl.congr' ?_
  filter_upwards [h] with L hh
  exact (trial_integral hp hh.1 hh.2.1 hh.2.2.1 L).2

theorem Feasible.upper (h : Feasible p v q M) (hp : Best p) (hv : Direction v)
    (hb : Q p v+ell p v < b) : ShapeUpper p b := by
  refine ⟨M,?_⟩
  filter_upwards [h,(h.converges hp hv).eventually (gt_mem_nhds hb)] with L hh hl
  have hn := hh.1.at_first
  rw [hh.2.1] at hn
  exact ⟨law (q L),hn,hh.1.support.mono fun _ hy ↦ ⟨hy.1.le,hy.2.le⟩,hh.2.2.1,hl.le⟩

theorem comparison_order (hl : ShapeLower p b) (hu : ShapeUpper p c) : b ≤ c := by
  obtain ⟨M,hh⟩ := hu
  obtain ⟨L,h₁,ν,hν,_,hf,h₂⟩ := (hl.and hh).exists
  have := hν.1
  exact (h₁ hν (hf.finite hν) hf.log_integrable).trans h₂

end Response

end MathPapers.OneSidedSmoothing
