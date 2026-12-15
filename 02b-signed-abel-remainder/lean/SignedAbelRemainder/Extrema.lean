module

public import SignedAbelRemainder.Support
public import Mathlib.Topology.Order.LiminfLimsup

/-! # Exact cluster intervals and extrema -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

lemma scalar_interval {F : K → ℝ} {X : ℝ → ℝ} (hc : Continuous F)
    (hx : ∀ U ≥ b, ContinuousOn X (Icc b U))
    (ht : Tendsto (fun u ↦ X u - F (orbit u)) atTop (𝓝 0)) :
    range F = Icc (liminf X atTop) (limsup X atTop) := by
  obtain ⟨L,hL⟩ := (isCompact_range hc).bddBelow
  obtain ⟨H,hH⟩ := (isCompact_range hc).bddAbove
  have hlo : IsBoundedUnder (· ≥ ·) atTop X := by
    refine ⟨L-1,?_⟩
    rw [eventually_map]
    filter_upwards [ht.eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with u hu
    change -1 < X u - F (orbit u) at hu
    change L-1 ≤ X u
    linarith [show L ≤ F (orbit u) from hL (mem_range_self _)]
  have hhi : IsBoundedUnder (· ≤ ·) atTop X := by
    refine ⟨H+1,?_⟩
    rw [eventually_map]
    filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with u hu
    change X u - F (orbit u) < 1 at hu
    linarith [show F (orbit u) ≤ H from hH (mem_range_self _)]
  have h := cluster_iff hc hx ht
  apply Subset.antisymm
  · intro y hy
    exact ⟨((h y).mpr hy).liminf_le hlo,((h y).mpr hy).le_limsup hhi⟩
  · obtain ⟨z,hz⟩ := (h _).mp (MapClusterPt.liminf hhi.isCoboundedUnder_ge hlo)
    obtain ⟨w,hw⟩ := (h _).mp (MapClusterPt.limsup hlo.isCoboundedUnder_le hhi)
    rw [← hz,← hw]
    exact intermediate_value_univ z w hc

/-- All continuous scalar observations, including linear combinations. -/
theorem joint_extrema {ι : Type*} [Fintype ι] (rh : RiemannHypothesis)
    {n : ι → ℕ} (hn : ∀ i, 2 ≤ n i) {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (c : ι → ℝ) {g : (ι → ℝ) → ℝ} (hg : Continuous g) :
    range (g ∘ vector n) =
      Icc (liminf (g ∘ path n r c) atTop) (limsup (g ∘ path n r c) atTop) :=
  scalar_interval (hg.comp (vector_cont rh _))
    (fun U hu ↦ hg.comp_continuousOn (path_cont rh _ _ _ U hu))
    (test_vanish (vector_cont rh _) (path_approx rh hn hr c) hg)

lemma observable_approx (rh : RiemannHypothesis) {n : ℕ} (hn : 2 ≤ n)
    {r : ℝ} (hr : 0 < r) (c : ℝ) :
    Tendsto (fun u ↦ R r c n u - observable n (orbit u)) atTop (𝓝 0) := by
  simp only [observable_orbit]
  exact profile_limit rh hr _ hn

theorem profile_extrema (rh : RiemannHypothesis) {n : ℕ} (hn : 2 ≤ n)
    {r : ℝ} (hr : 0 < r) (c : ℝ) :
    range (observable n) =
      Icc (liminf (R r c n) atTop) (limsup (R r c n) atTop) :=
  scalar_interval (observable_cont rh _) (fun _ hu ↦ R_cont rh _ _ _ hu)
    (observable_approx rh hn hr c)

end
end MathPapers.SignedAbel
