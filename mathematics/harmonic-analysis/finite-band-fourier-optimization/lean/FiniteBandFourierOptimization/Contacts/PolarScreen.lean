-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.PolarScreen. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Contacts.FiniteZeros

/-!
# A norming Fourier functional on every positive band
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {ν μ : Measure ℝ} {a L T t : ℝ} {q : ℝ → ℂ}

def polar (ν : Measure ℝ) (T : ℝ) : ℝ → ℂ :=
  (Iic T).indicator (fun t ↦ conj (phase (1-charFun ν t)))

theorem on_band (ν : Measure ℝ) (ht : t ≤ T) :
    polar ν T t = conj (phase (1-charFun ν t)) :=
  indicator_of_mem ht _

theorem polar_norm (ν : Measure ℝ) (ht : t ≤ T) : ‖polar ν T t‖ = 1 := by
  rw [on_band ν ht,RCLike.norm_conj,phase_norm]

theorem norming (ν : Measure ℝ) (ht : t ≤ T) :
    polar ν T t * charFun ν t = (‖charFun ν t‖:ℂ) := by
  rw [on_band ν ht,mul_comm]
  simpa only [sub_sub_cancel] using phase_norming (1-charFun ν t)

theorem polar_chord (hn : LawAt ν a) (ht : 0 < t) (hu : t ≤ T) :
    ‖polar ν T t-1‖ ≤ 2*(t*a) := by
  rw [on_band ν hu,norm_sub_rev,← map_one (starRingEnd ℂ),← map_sub,RCLike.norm_conj,map_one]
  have hh := hn.chord t
  rw [abs_of_pos ht, norm_sub_rev] at hh
  exact (phase_bound _).trans (mul_le_mul_of_nonneg_left hh (by norm_num))

theorem polar_screen (hn : LawAt ν a) (ht : 0 < T) (ha : a ≤ L) :
    Screen (polar ν T) T (2*L+1/T) := by
  have := hn.1
  have hL : 0 ≤ L := (show 0 ≤ a from by
    rw [← hn.2.2.2];exact integral_nonneg_of_ae hn.2.1).trans ha
  have ho : ∀ s, T < s → polar ν T s = 0 := fun _ h ↦
    indicator_of_notMem (notMem_Iic.mpr h) _
  refine ⟨Measurable.indicator (by fun_prop) measurableSet_Iic,?_,ho,?_⟩
  · intro t
    rcases le_or_gt t T with hh|hh
    · exact (polar_norm ν hh).le
    rw [ho t hh,norm_zero]
    exact zero_le_one
  intro t hh
  rcases le_or_gt t T with hu|hu
  · refine (polar_chord hn hh hu).trans ?_
    linarith only [mul_le_mul_of_nonneg_left ha hh.le,show 0 ≤ t*(1/T) by positivity]
  rw [ho t hu,zero_sub,norm_neg,norm_one]
  have hi := (one_le_div ht).mpr hu.le
  rw [mul_add,mul_one_div]
  exact le_add_of_nonneg_of_le (by positivity) hi

theorem field_exact (hn : LawAt ν a) (ht : 0 < T) :
    (∫ x, shortBill (polar ν T) T x ∂ν) = shortCost ν T := by
  have := hn.1
  have hi := (polar_screen hn ht le_rfl).product hn
  unfold shortBill shortCost
  rw [integral_integral_swap hi]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t h
  dsimp only
  rw [mean_line _ hn,evaluation,norming ν h.2,Complex.ofReal_re,kernel]

end Cutoff

end MathPapers.FiniteBandFourierOptimization
