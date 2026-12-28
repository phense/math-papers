-- SPDX-License-Identifier: CC-BY-4.0
module

public import PolynomialLiCriterion.Intersective
public import PolynomialLiCriterion.Rate
import Mathlib.Tactic

/-!
# A fixed family on an arbitrary growing polynomial

No congruence condition is needed to describe the cluster set of the
normalized coefficients. Each neighborhood of each cluster point is reached
with bounded gaps.
-/

public section
noncomputable section
namespace PolynomialLi
open Filter Topology Polynomial
variable {ι : Type*} {w : ι → ℂ} {M : ℝ} {F : Finset ι} {P : ℤ[X]}

/-- The real sum of the dominant phases on the full integer orbit. -/
@[expose] def profile (w : ι → ℂ) (M : ℝ) (F : Finset ι) (P : ℤ[X]) (j : ℤ) : ℝ :=
  ∑ i ∈ F, ((w i / (M : ℂ)) ^ P.eval j).re

theorem Dominant.profile_returns (h : Dominant w M F) (P : ℤ[X]) (j : ℤ)
    {U : Set ℝ} (hU : U ∈ 𝓝 (profile w M F P j)) :
    BoundedGaps fun k : ℕ ↦ profile w M F P k ∈ U := by
  let z : F → Circle := fun i ↦
    ⟨w i / (M : ℂ), mem_sphere_zero_iff_norm.mpr (h.unit i i.property)⟩
  let g (x : F → Circle) := ∑ i, (x i : ℂ).re
  have hc : Continuous g := by unfold g; fun_prop
  have he (t : ℤ) : g (z ^ P.eval t) = profile w M F P t := by
    unfold profile
    rw [← Finset.sum_coe_sort F]
    rfl
  rw [← he] at hU
  have hu : g ⁻¹' U ∈ 𝓝 (z ^ P.eval j) := hc.continuousAt hU
  exact (translated_returns z P j hu).mono_eventually (Eventually.of_forall fun k hk ↦ by
    rw [← he]
    exact hk)

theorem Dominant.profile_error (h : Dominant w M F) (hw : Admissible w)
    (hd : 0 < P.natDegree) (hl : 0 < P.leadingCoeff) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, dist (-coeff w (index P k) / M^(index P k))
      (profile w M F P k) < ε := by
  have ht := index_tendsto hd hl
  have herr := (h.normalized hw).comp ht
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    (Metric.tendsto_nhds.mp herr ε hε)] with k hk he
  have hk' : (index P k : ℤ) = P.eval (k : ℤ) :=
    Int.toNat_of_nonneg ((index_pos_iff P k).mp hk).le
  simpa only [Real.dist_eq, sub_zero, Function.comp_apply, profile, signal, ← hk',
    zpow_natCast] using he

theorem Dominant.profile_gaps (h : Dominant w M F) (hw : Admissible w)
    (hd : 0 < P.natDegree) (hl : 0 < P.leadingCoeff) {x : ℝ}
    (hx : x ∈ closure (Set.range (profile w M F P))) {U : Set ℝ} (hU : U ∈ 𝓝 x) :
    BoundedGaps fun k ↦ -coeff w (index P k) / M^(index P k) ∈ U := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
  have he := half_pos hε
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := Metric.mem_closure_iff.mp hx _ he
  have hj' : Metric.ball x (ε/2) ∈ 𝓝 (profile w M F P j) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rwa [dist_comm]))
  refine (h.profile_returns P j hj').mono_eventually ?_
  filter_upwards [h.profile_error hw hd hl he] with k hk
  intro hp
  apply hball
  rw [Metric.mem_ball] at hp ⊢
  exact (dist_triangle _ (profile w M F P k) _).trans_lt
    ((add_lt_add hk hp).trans_eq (add_halves ε))

theorem Dominant.cluster_iff (h : Dominant w M F) (hw : Admissible w)
    (hd : 0 < P.natDegree) (hl : 0 < P.leadingCoeff) (x : ℝ) :
    MapClusterPt x atTop (fun k ↦ -coeff w (index P k) / M^(index P k)) ↔
      x ∈ closure (Set.range (profile w M F P)) := by
  rw [mapClusterPt_iff_frequently]
  constructor
  · intro hx
    refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    have he := half_pos hε
    obtain ⟨k,hk,hp⟩ := ((hx _ (Metric.ball_mem_nhds x he)).and_eventually
      (h.profile_error hw hd hl he)).exists
    rw [Metric.mem_ball, dist_comm] at hk
    exact ⟨_,⟨k,rfl⟩, (dist_triangle _ _ _).trans_lt
      ((add_lt_add hk hp).trans_eq (add_halves ε))⟩
  · exact fun hx _ hU ↦ (h.profile_gaps hw hd hl hx hU).frequently

end PolynomialLi
