module

public import SignedAbelRemainder.Mean
public import SignedAbelRemainder.Density

/-! # Equidistribution of the entire lifted orbit -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

open VonKochPrimeError.Single
open Complex (ZetaZeroIdx zetaZeroVal)
open scoped ComplexConjugate

lemma haar_integrable {E : Type*} [NormedAddCommGroup E] {f : K → E}
    (hc : Continuous f) : Integrable f haarK :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma mean_span (f : C(K,ℂ)) (hf : f ∈ Submodule.span ℂ (tones : Set C(K,ℂ))) :
    Tendsto (timeMean (f ∘ orbit)) atTop (𝓝 (∫ z, f z ∂haarK)) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨_,hw⟩ := h
    exact mean_character hw f.continuous
  | zero =>
    unfold timeMean
    simp
  | add f g _ _ hf hg =>
    rw [show (∫ z, (f+g) z ∂haarK) = (∫ z, f z ∂haarK) + ∫ z, g z ∂haarK from
      integral_add (haar_integrable f.continuous) (haar_integrable g.continuous)]
    refine (hf.add hg).congr' (Eventually.of_forall fun U ↦ ?_)
    exact (mean_add (f.continuous.comp orbit_cont) (g.continuous.comp orbit_cont) U).symm
  | smul a f _ hf =>
    simp only [ContinuousMap.smul_apply,integral_smul]
    refine (hf.const_smul a).congr' (Eventually.of_forall fun U ↦ ?_)
    simp only [timeMean,Function.comp_apply,ContinuousMap.smul_apply,intervalIntegral.integral_smul]
    rw [smul_comm]

lemma mean_distance (f g : C(K,ℂ)) {U : ℝ} (hu : b < U) :
    dist (timeMean (f ∘ orbit) U) (timeMean (g ∘ orbit) U) ≤ dist f g := by
  rw [dist_eq_norm,← mean_sub ((f.continuous.comp orbit_cont).intervalIntegrable _ _)
    ((g.continuous.comp orbit_cont).intervalIntegrable _ _)]
  exact mean_bound hu fun t _ ↦ by
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist _

lemma haar_distance (f g : C(K,ℂ)) :
    dist (∫ z, f z ∂haarK) (∫ z, g z ∂haarK) ≤ dist f g := by
  rw [dist_eq_norm,← integral_sub (haar_integrable f.continuous) (haar_integrable g.continuous)]
  have he : ∀ᵐ z ∂haarK, ‖f z - g z‖ ≤ dist f g :=
    Eventually.of_forall fun z ↦ by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _
  simpa using norm_integral_le_of_norm_le_const he

theorem orbit_complex_mean (f : C(K,ℂ)) :
    Tendsto (timeMean (f ∘ orbit)) atTop (𝓝 (∫ z, f z ∂haarK)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hd : 0 < ε/3 := by positivity
  obtain ⟨g,hg,hfg⟩ := tones_dense.exists_dist_lt f hd
  filter_upwards [eventually_gt_atTop b,Metric.tendsto_nhds.mp (mean_span g hg) _ hd]
    with U hU hmean
  have ha := (mean_distance f g hU).trans_lt hfg
  have hb := (haar_distance g f).trans_lt ((dist_comm f g) ▸ hfg : dist g f < ε/3)
  refine (dist_triangle _ (timeMean (g ∘ orbit) U) _).trans_lt ?_
  have h := dist_triangle (timeMean (g ∘ orbit) U)
    (∫ z, g z ∂haarK) (∫ z, f z ∂haarK)
  linarith

/-- No hypothesis on zeros is needed for equidistribution on the closure. -/
theorem orbit_mean {f : K → ℝ} (hf : Continuous f) :
    Tendsto (timeMean (f ∘ orbit)) atTop (𝓝 (∫ z, f z ∂haarK)) := by
  let g : C(K,ℂ) := ⟨fun z ↦ f z,Complex.continuous_ofReal.comp hf⟩
  have h := Complex.continuous_re.continuousAt.tendsto.comp (orbit_complex_mean g)
  unfold timeMean at h ⊢
  simpa only [g,Function.comp_def,ContinuousMap.coe_mk,Complex.real_smul,
    intervalIntegral.integral_ofReal,integral_complex_ofReal,← Complex.ofReal_mul,Complex.ofReal_re,
    smul_eq_mul] using h

end
end MathPapers.SignedAbel
