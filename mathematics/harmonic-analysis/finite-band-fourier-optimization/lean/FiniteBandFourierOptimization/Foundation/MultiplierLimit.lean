-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.MultiplierLimit. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.PositiveMultiplier

/-!
# Positive multipliers are closed under bounded pointwise limits
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Causal

variable {F : ℕ → ℝ → ℂ} {Z : ℝ → ℂ} {d : Prop}

theorem back_limit {b : ℝ → ℝ} (hi : ∀ n, Integrable (F n)) (hb : Integrable b)
    (hu : ∀ n t, ‖F n t‖ ≤ b t)
    (ht : ∀ t, Tendsto (fun n ↦ F n t) atTop (𝓝 (Z t))) (x : ℝ) :
    Tendsto (fun n ↦ back (F n) x) atTop (𝓝 (back Z x)) := by
  let G (n : ℕ) (t : ℝ) := wave (-t) x * F n t
  have hh : Tendsto (fun n ↦ ∫ t, G n t) atTop (𝓝 (∫ t, wave (-t) x * Z t)) :=
    tendsto_integral_of_dominated_convergence b
      (fun n ↦ (inverse_integrable (hi n) x).aestronglyMeasurable) hb
      (fun n ↦ ae_of_all _ fun t ↦ by simpa only [G,norm_mul,wave_norm,one_mul] using hu n t)
      (ae_of_all _ fun t ↦ (ht t).const_mul _)
  exact (Complex.continuous_re.continuousAt.tendsto.comp hh).div_const _

theorem Positive.limit {b : ℝ → ℝ} (hf : ∀ n, Positive (F n) d) (hb : Integrable b)
    (hu : ∀ n t, ‖F n t‖ ≤ b t)
    (ht : ∀ t, Tendsto (fun n ↦ F n t) atTop (𝓝 (Z t))) :
    Positive Z d := by
  have hi := fun n ↦ (hf n).l1
  have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hi n).aestronglyMeasurable)
    (ae_of_all volume ht)
  have he := back_limit hi hb hu ht
  refine ⟨hb.mono' hm (ae_of_all _ fun t ↦ le_of_tendsto (ht t).norm
    (.of_forall fun n ↦ hu n t)),fun x ↦ ge_of_tendsto (he x)
    (.of_forall fun n ↦ (hf n).nn x),fun hd x hx ↦ ?_⟩
  exact tendsto_nhds_unique (he x) (tendsto_const_nhds.congr'
    (.of_forall fun n ↦ ((hf n).left hd x hx).symm))

theorem Keeps.limit {C : ℝ} (hf : ∀ n, Keeps (F n))
    (hu : ∀ n t, ‖F n t‖ ≤ C)
    (ht : ∀ t, Tendsto (fun n ↦ F n t) atTop (𝓝 (Z t))) : Keeps Z := by
  intro G d hG
  refine Positive.limit (fun n ↦ hf n hG) (hG.l1.norm.const_mul C) (fun n t ↦ ?_)
    (fun t ↦ (ht t).mul_const _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hu n t) (norm_nonneg _)

end Causal

end MathPapers.FiniteBandFourierOptimization
