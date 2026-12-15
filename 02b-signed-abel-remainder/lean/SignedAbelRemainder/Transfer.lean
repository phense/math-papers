module

public import SignedAbelRemainder.Equidistribution
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Stability of orbit means under a vanishing perturbation -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

lemma mean_vanish {f : ℝ → ℝ} (hf : Local f) (ht : Tendsto f atTop (𝓝 0)) :
    Tendsto (timeMean f) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hd := half_pos hε
  obtain ⟨V,hV⟩ := eventually_atTop.1 ((eventually_ge_atTop b).and
    (Metric.tendsto_nhds.mp ht _ hd))
  have hv := (hV V le_rfl).1
  have hc : Tendsto (fun U ↦ (U-b)⁻¹ * prim f V) atTop (𝓝 0) := by
    simpa using inv_length_zero.mul_const (prim f V)
  filter_upwards [eventually_gt_atTop V,Metric.tendsto_nhds.mp hc _ hd] with U hU h
  have hp := sub_pos.mpr (hv.trans_lt hU)
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := f) (a := V) (b := U) (C := ε/2) (by
      rw [uIoc_of_le hU.le]
      intro t ht
      simpa only [dist_zero_right] using (hV t ht.1.le).2.le)
  rw [abs_of_pos (sub_pos.mpr hU)] at he
  have hg : ‖(U-b)⁻¹ * (∫ t in V..U, f t)‖ ≤ ε/2 := by
    rw [norm_mul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp,mul_comm]
    exact he.trans (mul_le_mul_of_nonneg_left (by linarith) hd.le)
  rw [dist_zero_right] at h
  rw [dist_zero_right,timeMean,smul_eq_mul,← intervalIntegral.integral_add_adjacent_intervals
    (hf V hv) ((hf V hv).symm.trans (hf U (hv.trans hU.le))),mul_add]
  exact (norm_add_le ..).trans_lt (by unfold prim at h; linarith)

variable {E : Type*} [NormedAddCommGroup E] {X : ℝ → E} {F : K → E}

/-- Continuity on a compact image suffices, even for unbounded tests. -/
lemma test_vanish (hc : Continuous F)
    (ht : Tendsto (fun u ↦ X u - F (orbit u)) atTop (𝓝 0))
    {g : E → ℝ} (hg : Continuous g) :
    Tendsto (fun u ↦ g (X u) - g (F (orbit u))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformity_basis_dist.mem_iff.mp
    ((isCompact_range hc).uniformContinuousAt_of_continuousAt g
      (fun _ _ ↦ hg.continuousAt) (Metric.dist_mem_uniformity hε))
  filter_upwards [Metric.tendsto_nhds.mp ht _ hδ] with u hu
  rw [dist_zero_right,← dist_eq_norm,dist_comm] at hu ⊢
  exact hd (a := (F (orbit u), X u)) hu (mem_range_self _)

theorem perturbed_mean (hc : Continuous F)
    (hx : ∀ U ≥ b, ContinuousOn X (Icc b U))
    (ht : Tendsto (fun u ↦ X u - F (orbit u)) atTop (𝓝 0))
    {g : E → ℝ} (hg : Continuous g) :
    Tendsto (timeMean (g ∘ X)) atTop (𝓝 (∫ z, g (F z) ∂haarK)) := by
  have hf := (hg.comp hc).comp orbit_cont
  have hi (U : ℝ) (hu : b ≤ U) := (hg.comp_continuousOn (hx U hu)).intervalIntegrable_of_Icc
    (μ := volume) hu
  have he := mean_vanish
    (fun U hu ↦ (hi U hu).sub (hf.intervalIntegrable _ _)) (test_vanish hc ht hg)
  have h := he.add (orbit_mean (hg.comp hc))
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop b] with U hU
  rw [mean_sub (hi U hU) (hf.intervalIntegrable _ _),sub_add_cancel]

end
end MathPapers.SignedAbel
