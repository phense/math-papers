module

public import SignedAbelRemainder.Law

/-! # Joint laws and continuous-test means for arbitrary finite families -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

variable {ι : Type*}

def vector (n : ι → ℕ) (z : K) (i : ι) : ℝ := observable (n i) z

def path (n : ι → ℕ) (r c : ι → ℝ) (u : ℝ) (i : ι) : ℝ := R (r i) (c i) (n i) u

lemma vector_cont (rh : RiemannHypothesis) (n : ι → ℕ) : Continuous (vector n) :=
  continuous_pi fun i ↦ observable_cont rh (n i)

lemma path_cont (rh : RiemannHypothesis) (n : ι → ℕ) (r c : ι → ℝ) (U : ℝ) (hu : b ≤ U) :
    ContinuousOn (path n r c) (Icc b U) :=
  continuousOn_pi.mpr fun i ↦ R_cont rh (r i) (c i) (n i) hu

variable {n : ι → ℕ} {r : ι → ℝ}

lemma path_approx (rh : RiemannHypothesis) (hn : ∀ i, 2 ≤ n i)
    (hr : ∀ i, 0 < r i) (c : ι → ℝ) :
    Tendsto (fun u ↦ path n r c u - vector n (orbit u)) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simp only [Pi.sub_apply,path,vector,observable_orbit,Pi.zero_apply]
  exact profile_limit rh (hr i) (c i) (hn i)

variable [Fintype ι]

/-- The probability does not depend on the weights or additive constants.
Repeated, odd and inactive indices are allowed. -/
theorem joint_law (rh : RiemannHypothesis) (hn : ∀ i, 2 ≤ n i)
    (hr : ∀ i, 0 < r i) (c : ι → ℝ) (ν : Measure (ι → ℝ)) :
    HasLogLaw (path n r c) ν ↔ ν = law (vector n) :=
  log_law_iff (vector_cont rh _) (path_cont rh _ _ _) (path_approx rh hn hr c) ν

/-- All continuous tests, including mixed moments of every finite degree. -/
theorem joint_mean (rh : RiemannHypothesis) (hn : ∀ i, 2 ≤ n i)
    (hr : ∀ i, 0 < r i) (c : ι → ℝ) {g : (ι → ℝ) → ℝ} (hg : Continuous g) :
    Tendsto (timeMean (g ∘ path n r c)) atTop (𝓝 (∫ x, g x ∂law (vector n))) := by
  rw [law_integral (vector_cont rh _) hg]
  exact perturbed_mean (vector_cont rh _) (path_cont rh _ _ _) (path_approx rh hn hr c) hg

end
end MathPapers.SignedAbel
