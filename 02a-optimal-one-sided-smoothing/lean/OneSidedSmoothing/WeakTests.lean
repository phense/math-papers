module

public import OneSidedSmoothing.Auxiliary
public import OneSidedSmoothing.Tangent

/-!
# Extracting a subsequence for countably many real Hilbert space tests
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open Auxiliary (Space)

/-- Image compactness suffices. No sequential compactness of the entire
weak topology is needed. -/
theorem weak_tests {ι : Type} [Countable ι] (g : ι → Space)
    (u : ℕ → Space) (R : ℝ) (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ v : Space, ‖v‖ ≤ R ∧ ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ i, Tendsto (fun n ↦ inner ℝ (g i) (u (k n))) atTop (𝓝 (inner ℝ (g i) v)) := by
  let S := Metric.closedBall (0:Space) R
  let T (v : WeakSpace ℝ Space) (i : ι) :=
    inner ℝ (g i) ((toWeakSpace ℝ Space).symm v)
  have hc : Continuous T := by
    refine continuous_pi fun i ↦ ?_
    exact WeakBilin.eval_continuous (topDualPairing ℝ Space).flip
      (InnerProductSpace.toDual ℝ Space (g i))
  have hs : IsCompact (toWeakSpace ℝ Space '' S) :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
      Metric.isClosed_closedBall (convex_closedBall _ _) Metric.isBounded_closedBall
  have ht (n : ℕ) : T (toWeakSpace ℝ Space (u n)) ∈ T '' (toWeakSpace ℝ Space '' S) := by
    refine ⟨_,⟨u n,?_,rfl⟩,rfl⟩
    simpa [S,Metric.mem_closedBall] using hu n
  obtain ⟨_,⟨_,⟨v,hv,rfl⟩,rfl⟩,k,hk,h⟩ := (hs.image hc).tendsto_subseq ht
  exact ⟨v,by simpa [S,Metric.mem_closedBall] using hv,k,hk,tendsto_pi_nhds.mp h⟩

theorem norm_sq_toLp {f : ℝ → ℝ} (hf : MemLp f 2) :
    ‖hf.toLp f‖^2 = squareMass f := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ hx ↦ by
    simp only [Real.inner_apply,hx,sq])

theorem tests_subseq {ι : Type} [Countable ι] (g : ι → ℝ → ℝ) (hg : ∀ i, MemLp (g i) 2)
    {u : ℕ → ℝ → ℝ} {M : ℝ} (hu : ∀ n, MemLp (u n) 2)
    (hM : ∀ n, squareMass (u n) ≤ M) :
    ∃ v : ℝ → ℝ, MemLp v 2 ∧ squareMass v ≤ M ∧ ∃ k : ℕ → ℕ,
      StrictMono k ∧ ∀ i, Tendsto (fun n ↦ ∫ x, g i x * u (k n) x) atTop
        (𝓝 (∫ x, g i x * v x)) := by
  have hn : 0 ≤ M := (squareMass_nonneg _).trans (hM 0)
  have hh (n : ℕ) : ‖(hu n).toLp (u n)‖ ≤ √M := by
    apply le_of_sq_le_sq _ (sqrt_nonneg M)
    rw [sq_sqrt hn,norm_sq_toLp]
    exact hM n
  obtain ⟨v,hv,k,hk,h⟩ := weak_tests (fun i ↦ (hg i).toLp (g i)) _ _ hh
  have h₀ : squareMass v ≤ M := by
    have hl := pow_le_pow_left₀ (norm_nonneg v) hv 2
    rw [sq_sqrt hn,← real_inner_self_eq_norm_sq,L2.inner_def] at hl
    simpa only [Real.inner_apply,sq,squareMass] using hl
  refine ⟨v,Lp.memLp v,h₀,k,hk,fun i ↦ ?_⟩
  have ht := h i
  have he (f : Space) (r : ℝ → ℝ) (hr : ⇑f =ᵐ[volume] r) :
      inner ℝ ((hg i).toLp (g i)) f = ∫ x, g i x * r x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hg i).coeFn_toLp,hr] with x hx hy
    simp only [Real.inner_apply,hx,hy]
  rw [he v v EventuallyEq.rfl] at ht
  exact ht.congr (fun n ↦ he _ _ (hu _).coeFn_toLp)

end Response

end MathPapers.OneSidedSmoothing
