module

public import LindelofHypothesis.RationalPrimeSeries
public import PaperLib.Analysis.MellinTransform.Landau

/-!
# Detecting zeros with one fixed Laplace multiplier

Subtract the pole of the weighted prime series at one. A multiplier
K with K(0) equal to the main term leaves a divided difference at zero.
Landau's theorem then detects each zero for which K does not vanish.
The residue calculation allows multiple zeros.
-/

@[expose] public section
open Real Set Filter MeasureTheory
open scoped Topology
open MathPapers.LindelofHypothesis

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

/-- Subtract the pole at one in the translated variable. -/
def regular (z : ℂ) : ℂ := primeContinuation (1+z) - 1/z

private lemma principal {z : ℂ} (hz : -(1/2) < z.re) :
    AnalyticAt ℂ (fun w => primeContinuation (1+w) - zetaPrimeResidue (1+z)/(w-z)) z := by
  have he : 1/2 < (1+z).re := by simp; linarith
  have hi : AnalyticAt ℂ (fun w : ℂ => 1+w) z := by fun_prop
  simpa only [Function.comp_def,add_sub_add_left_eq_sub] using
    (primeContinuation_analytic he).comp hi

private lemma regular_zero : AnalyticAt ℂ regular 0 := by
  have he : zetaPrimeResidue 1 = 1 := by rw [zetaPrimeResidue_right (by simp),ite_eq_left rfl]
  unfold regular
  simpa only [add_zero,sub_zero,he] using principal (z := 0) (by simp)

private lemma regular_part {z : ℂ} (hz : -(1/2) < z.re) (hn : z ≠ 0) :
    AnalyticAt ℂ (fun w => regular w - zetaPrimeResidue (1+z)/(w-z)) z := by
  have hi : AnalyticAt ℂ (fun w : ℂ => 1/w) z :=
    analyticAt_const.fun_div analyticAt_id hn
  apply ((principal hz).fun_sub hi).congr
  exact Eventually.of_forall fun _ => sub_right_comm ..

theorem regular_real {s : ℝ} (hs : -(1/2) < s) : AnalyticAt ℂ regular (s : ℂ) := by
  by_cases h : s = 0
  · rw [h,Complex.ofReal_zero]
    exact regular_zero
  have he : zetaPrimeResidue (1+(s:ℂ)) = 0 := by
    rcases lt_or_gt_of_ne h with h'|h'
    · simpa only [Complex.ofReal_add,Complex.ofReal_one] using zetaPrimeResidue_real
        (x := 1+s) (by linarith) (by linarith)
    · rw [zetaPrimeResidue_right (by simp; linarith),ite_eq_right (by simpa using h)]
  simpa only [he,zero_div,sub_zero] using regular_part (z := (s:ℂ)) hs
    (Complex.ofReal_ne_zero.mpr h)

theorem regular_meromorphic {z : ℂ} (hz : -(1/2) < z.re) : MeromorphicAt regular z := by
  by_cases hn : z = 0
  · rw [hn]
    exact regular_zero.meromorphicAt
  have hm : MeromorphicAt (fun w => zetaPrimeResidue (1+z)/(w-z)) z :=
    analyticAt_const.meromorphicAt.fun_div
      (analyticAt_id.fun_sub analyticAt_const).meromorphicAt
  simpa only [sub_add_cancel] using (regular_part hz hn).meromorphicAt.fun_add hm

/-- The continuation of a corrected one-sided deficit. -/
def deficitTransform (K : ℂ → ℂ) (C α : ℝ) (z : ℂ) : ℂ :=
  C / (z+α) - dslope K 0 z - K z * regular z

lemma deficit_eq {K : ℂ → ℂ} {C α : ℝ} {z : ℂ} (hn : z ≠ 0) :
    deficitTransform K C α z =
      K 0 / z + C / (z+α) - K z * primeContinuation (1+z) := by
  rw [deficitTransform,regular,dslope_of_ne _ hn,slope_def_field,sub_zero]
  ring

private lemma analytic_lead {K : ℂ → ℂ} {α : ℝ} (C : ℝ) {z : ℂ} (hz : -α < z.re)
    (hk : AnalyticAt ℂ K z) :
    AnalyticAt ℂ (fun w : ℂ => (C:ℂ)/(w+α) - dslope K 0 w) z := by
  have hn : z + α ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp at hh
    linarith
  exact (analyticAt_const.fun_div (analyticAt_id.fun_add analyticAt_const) hn).fun_sub
    (hk.dslope _)

private lemma transform_mero {K : ℂ → ℂ} {α : ℝ} (C : ℝ) (hα : α ≤ 1/2)
    (hk : ∀ z : ℂ, -α < z.re → AnalyticAt ℂ K z) :
    MeromorphicOn (deficitTransform K C α) {z : ℂ | -α < z.re} := by
  intro z hz
  change -α < z.re at hz
  exact (analytic_lead C hz (hk z hz)).meromorphicAt.fun_sub
    ((hk z hz).meromorphicAt.fun_mul (regular_meromorphic (by linarith)))

private lemma transform_real {K : ℂ → ℂ} {α : ℝ} (C : ℝ) (hα : α ≤ 1/2)
    (hk : ∀ z : ℂ, -α < z.re → AnalyticAt ℂ K z) (s : ℝ) (hs : -α < s) :
    AnalyticAt ℂ (deficitTransform K C α) (s:ℂ) :=
  (analytic_lead C (z := (s:ℂ)) hs (hk _ hs)).fun_sub
    ((hk _ hs).fun_mul (regular_real (by linarith)))


/-- If the deficit is nonnegative, any zero in the open region
of continuation has to be cancelled by the fixed multiplier. -/
theorem hidden_zero {K : ℂ → ℂ} {α C : ℝ} (hα : α ≤ 1/2)
    (hk : ∀ z : ℂ, -α < z.re → AnalyticAt ℂ K z)
    {f : ℝ → ℝ} (hm : Measurable f) (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t)
    (hi : ∀ σ : ℝ, 0 < σ → IntegrableOn (fun t => f t * exp (-σ*t)) (Ioi 0))
    (ht : ∀ w : ℂ, 0 < w.re →
      (∫ t in Ioi (0:ℝ), (f t:ℂ)*Complex.exp (-w*t)) = deficitTransform K C α w)
    {z : ℂ} (hz : -α < z.re) (hr : z.re < 0) (hζ : riemannZeta (1+z) = 0) :
    K z = 0 := by
  let G (w : ℂ) := ∫ t in Ioi (0:ℝ), (f t:ℂ)*Complex.exp (-w*t)
  have he : deficitTransform K C α =ᶠ[𝓝[≠] z] G :=
    eventuallyEq_nhdsNE_of_laplace_nonneg hm hn hi (transform_mero C hα hk)
      ht (transform_real C hα hk) hz
  have hg : AnalyticAt ℂ G z :=
    (laplace_integrableOn_of_analyticOn_Ioi hm hn hi ht (transform_real C hα hk)).2.2.1 z hz
  have hz' : z ≠ 0 := fun h => by simp [h] at hr
  let r := zetaPrimeResidue (1+z)
  have hr' : r ≠ 0 := zetaPrimeResidue_nonzero (by simp; linarith) hζ
  let H (w : ℂ) := C / (w+α) - dslope K 0 w - K w * (regular w - r/(w-z))
  have hh : AnalyticAt ℂ H z := (analytic_lead C hz (hk z hz)).fun_sub
    ((hk z hz).fun_mul (regular_part (by linarith) hz'))
  have h₁ : ContinuousAt (fun w : ℂ => (w-z)*(H w - G w)) z :=
    (continuousAt_id.sub continuousAt_const).mul (hh.continuousAt.sub hg.continuousAt)
  have h₂ : ContinuousAt (fun w : ℂ => K w * r) z :=
    (hk z hz).continuousAt.mul continuousAt_const
  have h₃ : (fun w : ℂ => (w-z)*(H w - G w)) =ᶠ[𝓝[≠] z] (fun w => K w * r) := by
    filter_upwards [he,self_mem_nhdsWithin] with w hw hw'
    have hne : w-z ≠ 0 := sub_ne_zero.mpr hw'
    rw [← hw,deficitTransform]
    unfold H
    field_simp
    ring
  have hu := tendsto_nhds_unique_of_eventuallyEq
    (h₁.tendsto.mono_left nhdsWithin_le_nhds) (h₂.tendsto.mono_left nhdsWithin_le_nhds) h₃
  simp only [sub_self,zero_mul] at hu
  exact (mul_eq_zero.mp hu.symm).resolve_right hr'

end
end MathPapers.VonKochPrimeError.Single
