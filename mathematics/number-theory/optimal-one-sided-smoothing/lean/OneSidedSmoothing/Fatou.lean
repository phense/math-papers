module

public import OneSidedSmoothing.Cost
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# A real Fatou estimate that detects exceptional infinite limits
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace LogEnergy

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A sequence with an integrable lower bound can only diverge upward on
a null set if its integrals stay bounded above. We retain the sharp bound. -/
theorem fatou_with_poles {F : ℕ → α → ℝ} {b f : α → ℝ} {s : Set α} {C : ℝ}
    (hb : Integrable b μ) (hf : Measurable f)
    (hi : ∀ n, Integrable (F n) μ) (hl : ∀ n, b ≤ᵐ[μ] F n)
    (hu : ∀ n, (∫ x, F n x ∂μ) ≤ C)
    (ht : ∀ᵐ x ∂μ, (x ∈ s → Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) ∧
      (x ∉ s → Tendsto (fun n ↦ F n x) atTop atTop)) :
    (∀ᵐ x ∂μ, x ∈ s) ∧ Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C := by
  classical
  let G (n : ℕ) (x : α) := ENNReal.ofReal (F n x - b x)
  let g (x : α) := if x ∈ s then ENNReal.ofReal (f x-b x) else ∞
  have ht' : ∀ᵐ x ∂μ, Tendsto (fun n ↦ G n x) atTop (𝓝 (g x)) := by
    filter_upwards [ht] with x hx
    by_cases h : x ∈ s
    · simp only [g,ite_eq_left h]
      exact ENNReal.tendsto_ofReal ((hx.1 h).sub_const _)
    · simp only [g,ite_eq_right h]
      simp only [G,sub_eq_add_neg]
      exact ENNReal.tendsto_ofReal_atTop.comp (tendsto_atTop_add_const_right _ _ (hx.2 h))
  have hm : AEMeasurable g μ :=
    (aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦
      ((hi n).aemeasurable.sub hb.aemeasurable).ennreal_ofReal.aestronglyMeasurable) ht').aemeasurable
  have he : (∫⁻ x, g x ∂μ) ≤ ENNReal.ofReal (C - ∫ x, b x ∂μ) := by
    have hlim : (fun x ↦ liminf (fun n ↦ G n x) atTop) =ᵐ[μ] g :=
      ht'.mono fun _ hx ↦ hx.liminf_eq
    rw [← lintegral_congr_ae hlim]
    refine (lintegral_liminf_le' (f := G) (fun n ↦
      ((hi n).aemeasurable.sub hb.aemeasurable).ennreal_ofReal)).trans
        (liminf_le_of_frequently_le (Eventually.frequently (.of_forall fun n ↦ ?_)))
    have hn : 0 ≤ᵐ[μ] fun x ↦ F n x-b x := (hl n).mono fun _ h ↦ sub_nonneg.mpr h
    unfold G
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ F n x - b x) ((hi n).sub hb) hn,
      integral_sub (hi n) hb]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub (hu n) le_rfl)
  have hs' : ∀ᵐ x ∂μ, x ∈ s := by
    filter_upwards [ae_lt_top' hm (he.trans_lt ENNReal.ofReal_lt_top).ne] with x hx
    by_contra h
    simp [g,h] at hx
  have hn : 0 ≤ᵐ[μ] fun x ↦ f x - b x := by
    filter_upwards [hs',ht,ae_all_iff.mpr hl] with x h hx h'
    exact sub_nonneg.mpr (ge_of_tendsto (hx.1 h) (.of_forall h'))
  have hge : g =ᵐ[μ] fun x ↦ ENNReal.ofReal (f x-b x) :=
    hs'.mono fun _ hx ↦ ite_eq_left hx
  rw [lintegral_congr_ae hge] at he
  have hint : Integrable (fun x ↦ f x - b x) μ :=
    ⟨hf.aestronglyMeasurable.sub hb.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  have hif : Integrable f μ := by
    simpa only [Pi.add_def,sub_add_cancel] using hint.add hb
  have hC := (integral_mono_ae hb (hi 0) (hl 0)).trans (hu 0)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hn,integral_sub hif hb,
    ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hC)] at he
  exact ⟨hs',hif,by linarith⟩

end LogEnergy

end MathPapers.OneSidedSmoothing
