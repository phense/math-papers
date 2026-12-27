-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.ScreenAverage. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Duality.CompactScreen

/-!
# Weak duality on a finite frequency interval, including atomic laws
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Plane

variable {q : ℝ → ℂ} {a T A B L t x : ℝ} {μ : Measure ℝ}

theorem Screen.product (h : Screen q T L) (hm : LawAt μ a) :
    Integrable (Function.uncurry (line q)) (μ.prod (volume.restrict (Ioc 0 T))) := by
  have := hm.1
  have hI : IsFiniteMeasure (volume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc];finiteness⟩
  have hi := ((hm.2.2.1.abs.add (integrable_const L)).add (integrable_const (1:ℝ))).comp_fst
    (volume.restrict (Ioc 0 T))
  refine hi.mono' h.line_measurable.aestronglyMeasurable ?_
  have he : ∀ᵐ z ∂μ.prod (volume.restrict (Ioc 0 T)), z.2 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  exact he.mono fun z hz ↦ h.line_bound _ hz.1

theorem mean_line (q : ℝ → ℂ) (hm : LawAt μ a) (t : ℝ) :
    (∫ x, line q x t ∂μ) = evaluation (fun s ↦ q s * charFun μ s) t := by
  have := hm.1
  have hi : Integrable (wave t) μ :=
    (integrable_const (1:ℝ)).mono' (by unfold wave;fun_prop) (ae_of_all _ fun x ↦ by simp)
  have he : (∫ x, (q t*wave t x).re ∂μ) = (q t*charFun μ t).re := by
    rw [charFun_apply_real,← integral_const_mul]
    exact integral_re (hi.const_mul (q t))
  have hi' : Integrable (fun x ↦ (q t*wave t x).re) μ := (hi.const_mul (q t)).re
  simp only [line,evaluation,integral_div,
    integral_sub hi' (integrable_const _),he,integral_const,probReal_univ,one_smul]

theorem Screen.expected (h : Screen q T L) (hm : LawAt μ a) (ht : 0 < t) :
    (∫ x, line q x t ∂μ) ≤ kernel μ t := by
  rw [mean_line q hm,evaluation,kernel]
  apply div_le_div_of_nonneg_right _ ht.le
  apply sub_le_sub_right
  exact (Complex.re_le_norm _).trans (by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (h.norm t))

def shortBill (q : ℝ → ℂ) (T x : ℝ) := ∫ t in Ioc 0 T, line q x t

theorem Screen.band_weak (hq : Screen q T L) (hm : LawAt μ a) :
    Integrable (shortBill q T) μ ∧ (∫ x, shortBill q T x ∂μ) ≤ shortCost μ T := by
  have := hm.1
  have hi := hq.product hm
  refine ⟨hi.integral_prod_left,?_⟩
  unfold shortBill
  rw [integral_integral_swap hi]
  exact setIntegral_mono_on hi.integral_prod_right (finite_segment hm T) measurableSet_Ioc
    fun t ht ↦ hq.expected hm ht.1

theorem Screen.weak (h : Screen q T L) (hT : 1 ≤ T) (hm : LawAt μ a) :
    Integrable (bill q) μ ∧ (∫ x, bill q x ∂μ) ≤ shortCost μ T := by
  rw [show bill q = _ from funext (h.bill_on hT)]
  exact h.band_weak hm

theorem Screen.minorant (h : Screen q T L) (hT : 1 ≤ T) (hm : LawAt μ a)
    (hb : ∀ x ≥ 0, A+B*x ≤ bill q x) : A+B*a ≤ shortCost μ T := by
  have := hm.1
  obtain ⟨hi,he⟩ := h.weak hT hm
  have hx : Integrable (fun x ↦ B*x) μ := hm.2.2.1.const_mul _
  have hc := integral_mono_ae ((integrable_const A).add hx) hi (hm.2.1.mono fun x ↦ hb x)
  rw [integral_add' (integrable_const A) hx,integral_const,probReal_univ,one_smul,
    integral_const_mul,hm.2.2.2] at hc
  exact hc.trans he

end Plane

end MathPapers.FiniteBandFourierOptimization
