-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.Smoothing. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Contact

/-!
# From a density to its normalized decreasing window
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

variable {p : ℝ → ℝ}

theorem Window.finite (hp : Window p) : FiniteCost (law p) := by
  rw [hp.at_first.finite_iff, hp.char]
  have hi : MemLp (fun t : ℝ ↦ t⁻¹) 2 (volume.restrict (Ioi 1)) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hh : 0 ≤ t := zero_le_one.trans (mem_Ioi.mp ht).le
    rw [Real.rpow_neg hh, Real.rpow_two, inv_pow]
  simp only [div_eq_mul_inv]
  exact (hp.hat_two.norm.restrict _).integrable_mul hi

theorem Window.surv_right (hp : Window p) {x : ℝ} (hx : 1 ≤ x) : surv (law p) x = 0 := by
  have he : law p (Ioi x) = 0 := measure_mono_null
    (t := {y : ℝ | y ∉ Ioo (0 : ℝ) 1}) (fun _ hy (h : _ ∈ Ioo (0 : ℝ) 1) ↦
    (hx.trans_lt (mem_Ioi.mp hy)).not_gt h.2) (ae_iff.mp hp.support)
  simp [surv, show 0 < x from zero_lt_one.trans_le hx, Measure.real, he]

/-- Divide the survival of the auxiliary density by its first moment. -/
def smooth (p : ℝ → ℝ) (x : ℝ) := surv (law p) x / first p

theorem Window.smooth_window (hp : Window p) : Window (FiniteBandFourierOptimization.smooth p) := by
  have := hp.prob
  have hi : Integrable (FiniteBandFourierOptimization.smooth p) :=
    hp.at_first.surv_integrable.div_const _
  have ho : ∀ x, x ∉ Ioo (0 : ℝ) 1 → FiniteBandFourierOptimization.smooth p x = 0 := by
    intro x hx
    by_cases h : x ≤ 0
    · simp [FiniteBandFourierOptimization.smooth, surv_nonpos _ h]
    · have h' : 1 ≤ x := le_of_not_gt (fun hl ↦ hx ⟨lt_of_not_ge h,hl⟩)
      simp [FiniteBandFourierOptimization.smooth, hp.surv_right h']
  have hn : ∀ x, 0 ≤ FiniteBandFourierOptimization.smooth p x :=
    fun x ↦ div_nonneg (surv_nonneg _ _) hp.first_pos.le
  refine ⟨⟨hi, ?_⟩, hn, ho, ?_⟩
  · refine (flat_window.l2.const_mul (1/first p)).of_le hi.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hn x), flat, indicator_of_mem hx,
        mul_one, abs_of_pos (one_div_pos.mpr hp.first_pos), FiniteBandFourierOptimization.smooth, surv,
        indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx.1)]
      exact div_le_div_of_nonneg_right measureReal_le_one hp.first_pos.le
    · rw [ho x hx, norm_zero]; exact norm_nonneg _
  · unfold FiniteBandFourierOptimization.smooth
    rw [integral_div, hp.at_first.surv_integral, div_self hp.first_pos.ne']

theorem Window.transform (hp : Window p) (t : ℝ) :
    ((first p * t : ℝ) : ℂ) * charFun (law (smooth p)) t =
      Complex.I * (1 - hat p t) := by
  have hh : hat (surv (law p)) t = (first p : ℂ) * hat (FiniteBandFourierOptimization.smooth p) t := by
    rw [hat, hat, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hx : (first p : ℂ) ≠ 0 := by exact_mod_cast hp.first_pos.ne'
    unfold FiniteBandFourierOptimization.smooth
    push_cast
    field_simp
  have ht := hp.at_first.char_surv t
  rw [hp.char, hh] at ht
  rw [hp.smooth_window.char, Complex.ofReal_mul]
  linear_combination -Complex.I * ht + (first p : ℂ)*t*hat (smooth p) t * Complex.I_sq

theorem Window.norming (hp : Window p) {t : ℝ} (ht : 0 < t) :
    (-Complex.I * conj (phase (hat p t))) * charFun (law (smooth p)) t =
    (‖charFun (law (smooth p)) t‖ : ℂ) := by
  have he := hp.transform t
  have hpos := mul_pos hp.first_pos ht
  have hn := congrArg norm he
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    norm_mul, Complex.norm_I, one_mul] at hn
  apply mul_left_cancel₀ (show ((first p * t : ℝ) : ℂ) ≠ 0 by exact_mod_cast hpos.ne')
  rw [← Complex.ofReal_mul, hn, mul_left_comm, he, ← phase_norming (hat p t)]
  linear_combination -(1 - hat p t) * conj (phase (hat p t)) * Complex.I_sq

end MathPapers.FiniteBandFourierOptimization
