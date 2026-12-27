-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.TailReturn. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Contacts.CutoffPrice

/-!
# Returning the far tail to the origin at a controlled frequency cost
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {ν : Measure ℝ} {a B t c : ℝ}

def discard (B : ℝ) := (Ioi B).indicator (id : ℝ → ℝ)
def trimmed (B x : ℝ) := x-discard B x

theorem discard_nonneg (hB : 0 ≤ B) (x : ℝ) : 0 ≤ discard B x := by
  rw [discard,indicator]
  split_ifs with h
  · exact hB.trans (mem_Ioi.mp h).le
  exact le_rfl

theorem discard_integrable (hn : LawAt ν a) (B : ℝ) :
    Integrable (discard B) ν := hn.2.2.1.indicator measurableSet_Ioi

theorem measurable_trimmed (B : ℝ) : Measurable (trimmed B) :=
  measurable_id.sub (measurable_id.indicator measurableSet_Ioi)

theorem trimmed_law (hn : LawAt ν a) (B : ℝ) :
    LawAt (ν.map (trimmed B)) (a-∫ x, discard B x ∂ν) := by
  have hm := measurable_trimmed B
  have hi := discard_integrable hn B
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hn.1,?_,?_,?_⟩
  · refine (ae_map_iff hm.aemeasurable (measurableSet_le measurable_const measurable_id)).mpr
      (hn.2.1.mono fun x hx ↦ ?_)
    rw [trimmed,discard,indicator]
    split_ifs <;> simp [hx]
  · exact (integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable).mpr
      (hn.2.2.1.sub hi)
  rw [integral_map hm.aemeasurable (show AEStronglyMeasurable (fun x : ℝ ↦ x) _
    from measurable_id.aestronglyMeasurable)]
  simp only [trimmed,integral_sub (show Integrable (fun x ↦ x) ν from hn.2.2.1) hi,hn.2.2.2]

theorem trimmed_chord (hB : 0 < B) (ht : 0 < t) (hx : 0 ≤ c)
    (hu : 1 ≤ c ∨ 2 ≤ t*c*B) (x : ℝ) :
    ‖wave t (trimmed B x)-wave t x‖ ≤ t*c*discard B x := by
  simp only [trimmed,discard,indicator,mem_Ioi,id_eq]
  split_ifs with h
  · rw [sub_self,wave_zero,norm_sub_rev]
    rcases hu with hu|hu
    · have h' := (point_law (hB.trans h).le).chord t
      rw [charFun_apply_real,integral_dirac,abs_of_pos ht] at h'
      refine h'.trans ?_
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ht.le hu) (hB.trans h).le
    · have h' := norm_sub_le (wave t x) 1
      rw [wave_norm,norm_one] at h'
      linarith only [h',hu,mul_le_mul_of_nonneg_left h.le (mul_nonneg ht.le hx)]
  simp

theorem trimmed_bill (hn : LawAt ν a) (hB : 0 < B) (ht : 0 < t) (hx : 0 ≤ c)
    (hu : 1 ≤ c ∨ 2 ≤ t*c*B) :
    kernel (ν.map (trimmed B)) t - kernel ν t ≤ c*(∫ x, discard B x ∂ν) := by
  have := hn.1
  have hm := measurable_trimmed B
  have hi : Integrable (wave t) ν :=
    (integrable_const (1:ℝ)).mono' (by unfold wave;fun_prop) (ae_of_all _ fun x ↦ by simp)
  have hj : Integrable (fun x ↦ wave t (trimmed B x)) ν :=
    (integrable_const (1:ℝ)).mono' (by unfold wave;fun_prop) (ae_of_all _ fun x ↦ by simp)
  rw [kernel,kernel,← sub_div,sub_sub_sub_cancel_right,div_le_iff₀' ht,← mul_assoc]
  refine (le_abs_self _).trans ((abs_norm_sub_norm_le _ _).trans ?_)
  rw [charFun_apply_real,charFun_apply_real,integral_map hm.aemeasurable
    (by fun_prop),← integral_const_mul]
  change ‖(∫ x, wave t (trimmed B x) ∂ν)-(∫ x, wave t x ∂ν)‖ ≤ _
  rw [← integral_sub hj hi]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (hj.sub hi).norm ((discard_integrable hn B).const_mul _) (trimmed_chord hB ht hx hu))

end Cutoff

end MathPapers.FiniteBandFourierOptimization
