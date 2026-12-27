-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.SignedCompetitor. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Duality.BilateralPrimitive
public import FiniteBandFourierOptimization.Duality.Exterior
public import FiniteBandFourierOptimization.Foundation.Profile
/-!
# Signed competitors with only two exterior conditions on their integrated tails
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Plane

structure UnitMass (f : ℝ → ℝ) : Prop where
  l1 : Integrable f
  moment : Integrable (fun y ↦ y*f y)
  mass : (∫ x, f x) = 1

structure Competitor (f : ℝ → ℝ) : Prop extends UnitMass f where
  high : IntegrableOn (fun t ↦ ‖hat f t‖/t) (Ioi 1)
  left : ∀ x ≤ 0, 1 ≤ tail f x
  right : ∀ x ≥ 1, 0 ≤ tail f x

variable {p f g : ℝ → ℝ} {a : ℝ}

theorem window_competitor (hp : Window p) : Competitor p := by
  refine ⟨⟨hp.l1,hp.moment_integrable,hp.mass⟩,?_,?_,fun _ _ ↦ integral_nonneg hp.nn⟩
  · rw [← hp.char]
    exact hp.at_first.finite_iff.mp hp.finite
  · intro x hx
    rw [tail,← integral_indicator measurableSet_Ioi,← hp.mass]
    exact le_of_eq (integral_congr_ae (ae_of_all _ fun y ↦ by
      by_cases h : y ∈ Ioi x
      · rw [indicator_of_mem h]
      rw [indicator_of_notMem h,hp.off y (fun hh ↦ h (hx.trans_lt hh.1))]))

theorem UnitMass.difference (h : UnitMass f) (hg : UnitMass g) : Balanced (f-g) := by
  refine ⟨h.l1.sub hg.l1,?_,?_⟩
  · simp only [Pi.sub_apply,mul_sub]
    exact h.moment.sub hg.moment
  · rw [integral_sub' h.l1 hg.l1,h.mass,hg.mass,sub_self]

theorem UnitMass.area (h : UnitMass f) (hg : UnitMass g) :
    (∫ x, tail (f-g) x) = first f-first g := by
  rw [(h.difference hg).area]
  simp only [Pi.sub_apply,mul_sub,integral_sub h.moment hg.moment,first]

theorem UnitMass.tail_difference (h : UnitMass f) (hg : UnitMass g) (x : ℝ) :
    tail (f-g) x = tail f x - tail g x :=
  integral_sub' h.l1.integrableOn hg.l1.integrableOn

theorem Competitor.spectrum (h : Competitor f) (hg : Competitor g) :
    Integrable (hat (tail (f-g))) := by
  have hh := h.difference hg.toUnitMass
  have hc := continuous_hat hh.integrable
  refine integrable_of_pos_norm hc.aestronglyMeasurable ?_ (fun t ↦ by simp [hat_neg])
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1),integrableOn_union]
  refine ⟨hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self,?_⟩
  refine Integrable.mono' (h.high.add hg.high) hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := zero_lt_one.trans (mem_Ioi.mp ht)
  have he := norm_sub_le (hat f t) (hat g t)
  rw [← hat_sub h.l1 hg.l1,← hh.frequency,norm_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht'] at he
  rw [Pi.add_apply,← add_div,le_div_iff₀ ht',mul_comm]
  exact he

theorem Competitor.change (h : Competitor f) (hg : Window g) : Change (tail (f-g)) := by
  have hk := window_competitor hg
  have hh := h.difference hk.toUnitMass
  refine ⟨hh.integrable,tail_continuous hh.l1,h.spectrum hk,fun x hx ↦ ?_⟩
  rw [h.tail_difference hk.toUnitMass,sub_nonneg]
  rcases le_or_gt x 0 with hl|hl
  · exact (setIntegral_le_integral hg.l1 (ae_of_all _ hg.nn)).trans
      (hg.mass.trans_le (h.left x hl))
  have hr : 1 ≤ x := le_of_not_gt (fun hy ↦ hx ⟨hl,hy⟩)
  have hz : tail g x = 0 := setIntegral_eq_zero_of_forall_eq_zero
    (fun _ hy ↦ hg.off _ (fun h' ↦ (hr.trans (mem_Ioi.mp hy).le).not_gt h'.2))
  exact hz.trans_le (h.right x hr)

end Plane

end MathPapers.FiniteBandFourierOptimization
