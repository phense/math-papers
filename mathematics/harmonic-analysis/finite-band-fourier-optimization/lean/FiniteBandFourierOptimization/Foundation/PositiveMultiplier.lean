-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.PositiveMultiplier. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Phase

/-!
# Multipliers preserving positivity and one-sided support of an inverse transform
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Causal

/-- The extra support assertion is optional. -/
structure Positive (F : ℝ → ℂ) (d : Prop) : Prop where
  l1 : Integrable F
  nn : ∀ x, 0 ≤ back F x
  left : d → ∀ x ≤ 0, back F x = 0

def Keeps (Z : ℝ → ℂ) : Prop :=
  ∀ ⦃F : ℝ → ℂ⦄ ⦃d : Prop⦄, Positive F d → Positive (fun t ↦ Z t * F t) d

variable {F G Z Y : ℝ → ℂ} {d : Prop} {a : ℝ}

theorem Positive.forget (hf : Positive F d) : Positive F False :=
  ⟨hf.l1,hf.nn,fun h ↦ h.elim⟩

theorem Positive.reflect (hf : Positive F d) : Positive (fun t ↦ conj (F t)) False := by
  refine ⟨hf.l1.norm.mono' hf.l1.aestronglyMeasurable.star
    (ae_of_all _ fun t ↦ (Complex.norm_conj (F t)).le),fun x ↦ ?_,fun h ↦ h.elim⟩
  rw [back_conj]
  exact hf.nn _

theorem Positive.add (hf : Positive F d) (hg : Positive G d) :
    Positive (fun t ↦ F t + G t) d := by
  refine ⟨hf.l1.add hg.l1,fun x ↦ ?_,fun hd x hx ↦ ?_⟩
  · rw [back_add hf.l1 hg.l1]
    exact add_nonneg (hf.nn x) (hg.nn x)
  rw [back_add hf.l1 hg.l1,hf.left hd x hx,hg.left hd x hx,zero_add]

theorem Positive.smul (hf : Positive F d) (ha : 0 ≤ a) :
    Positive (fun t ↦ a • F t) d := by
  refine ⟨hf.l1.smul a,fun x ↦ ?_,fun hd x hx ↦ ?_⟩
  · rw [back_smul];exact mul_nonneg ha (hf.nn x)
  rw [back_smul,hf.left hd x hx,mul_zero]

theorem Positive.mean_zero (hf : Positive F True) : (∫ t, (F t).re) = 0 := by
  rw [← back_zero hf.l1,hf.left trivial _ le_rfl,mul_zero]

theorem Keeps.one : Keeps (fun _ ↦ 1) := by
  intro F d hF
  simpa only [one_mul] using hF

theorem Keeps.add (hz : Keeps Z) (hy : Keeps Y) : Keeps (fun t ↦ Z t+Y t) := by
  intro F d hF
  simp only [add_mul]
  exact (hz hF).add (hy hF)

theorem Keeps.mul (hz : Keeps Z) (hy : Keeps Y) : Keeps (fun t ↦ Z t*Y t) := by
  intro F d hF
  simp only [mul_assoc]
  exact hz (hy hF)

theorem Keeps.smul (hz : Keeps Z) (ha : 0 ≤ a) : Keeps (fun t ↦ a • Z t) := by
  intro F d hF
  simp only [smul_mul_assoc]
  exact (hz hF).smul ha

theorem Keeps.reflected (hz : Keeps Z) (hf : Positive F d) :
    Positive (fun t ↦ conj (Z t) * F t) False := by
  simpa only [map_mul,starRingEnd_self_apply] using (hz hf.reflect).reflect

theorem Keeps.measure {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hs : ∀ᵐ x ∂μ, 0 ≤ x) : Keeps (charFun μ) := by
  intro F d hF
  have he (x : ℝ) :
      back (fun t ↦ charFun μ t * F t) x = ∫ y, back F (x-y) ∂μ := by
    simpa only [one_mul] using back_char_mul (σ:=μ) hF.l1 1 x
  refine ⟨hF.l1.bdd_mul continuous_charFun.aestronglyMeasurable
    (ae_of_all _ fun t ↦ norm_charFun_le (μ:=μ) t),fun x ↦ ?_,fun hd x hx ↦ ?_⟩
  · rw [he];exact integral_nonneg fun _ ↦ hF.nn _
  rw [he]
  exact integral_eq_zero_of_ae <| hs.mono fun y hy ↦ hF.left hd _ (sub_nonpos.mpr (hx.trans hy))

end Causal

end MathPapers.FiniteBandFourierOptimization
