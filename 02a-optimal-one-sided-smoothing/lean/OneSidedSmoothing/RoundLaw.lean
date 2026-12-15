module

public import OneSidedSmoothing.GridLaw

/-!
# A measure version of linear rounding and its alias formula
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


open Finset

def rounded (μ : Measure ℝ) (j : ℕ) := ∫ x, tent (x-j) ∂μ

variable {N : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem tent_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (j : ℕ) :
    Integrable (fun x : ℝ ↦ tent (x-j)) μ := by
  refine (integrable_const (1:ℝ)).mono'
    ((tent_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable) ?_
  exact ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (tent_nonneg _),tent]
    exact max_le (sub_le_self _ (abs_nonneg _)) zero_le_one

theorem rounded_weights (hs : ∀ᵐ x ∂μ, x ∈ Ico (0:ℝ) N) : Weights N (rounded μ) := by
  refine ⟨fun _ ↦ integral_nonneg (fun _ ↦ tent_nonneg _),?_⟩
  unfold rounded
  rw [← integral_finsetSum _ (fun j _ ↦ tent_int μ j)]
  simpa only [integral_const,probReal_univ,one_smul] using
    (integral_congr_ae (hs.mono fun _ hx ↦ finite_tents hx))

theorem rounded_mean (hs : ∀ᵐ x ∂μ, x ∈ Ico (0:ℝ) N) :
    mean N (rounded μ) = ∫ x, x ∂μ := by
  simp only [mean,rounded,← integral_mul_const]
  rw [← integral_finsetSum _ (fun j _ ↦ (tent_int μ j).mul_const (j:ℝ))]
  exact integral_congr_ae (hs.mono fun _ hx ↦ finite_mean hx)

theorem rounded_second (hs : ∀ᵐ x ∂μ, x ∈ Ico (0:ℝ) N)
    (hi : Integrable (fun x : ℝ ↦ x^2) μ) :
    second N (rounded μ) ≤ (∫ x, x^2 ∂μ) + 1/4 := by
  have ha (j : ℕ) (_ : j ∈ range (N+1)) := (tent_int μ j).mul_const ((j:ℝ)^2)
  simp only [second,rounded,← integral_mul_const]
  rw [← integral_finsetSum _ ha]
  refine le_trans (integral_mono_ae (integrable_finsetSum _ ha) (hi.add (integrable_const (1/4:ℝ)))
    (hs.mono fun _ hx ↦ finite_second hx)) ?_
  simp only [Pi.add_apply]
  rw [integral_add hi (integrable_const (1/4:ℝ))]
  simp

theorem int_wave (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    Integrable (wave t) μ :=
  (integrable_const (1:ℝ)).mono' (by unfold wave; fun_prop) (ae_of_all _ fun x ↦ by simp)

theorem rounded_alias (hs : ∀ᵐ x ∂μ, x ∈ Ico (0:ℝ) N) (t : ℝ) :
    charFun (grid N (rounded μ)) t =
      ∑' k : ℤ, (factor (freq t k):ℂ) * charFun μ (freq t k) := by
  have hi (j : ℕ) (_ : j ∈ range (N+1)) :
      Integrable (fun x ↦ wave t j * (tent (x-j):ℂ)) μ :=
    (tent_int μ j).ofReal.const_mul (wave t j)
  have he : charFun (grid N (rounded μ)) t =
      ∫ x, ∑ j ∈ range (N+1), wave t j * (tent (x-j):ℂ) ∂μ := by
    rw [(rounded_weights hs).char,integral_finsetSum _ hi]
    apply sum_congr rfl
    intro j _
    rw [mul_comm,integral_const_mul,rounded]
    exact congrArg (wave t j * ·) (integral_ofReal (𝕜 := ℂ)).symm
  have hj (k : ℤ) := (int_wave μ (freq t k)).const_mul (factor (freq t k):ℂ)
  have hh : Summable (fun k : ℤ ↦
      ∫ x, ‖(factor (freq t k):ℂ) * wave (freq t k) x‖ ∂μ) := by
    simpa only [norm_mul,wave_norm,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (factor_nonneg _), integral_const,probReal_univ,one_smul]
      using factor_summable t
  rw [he,integral_congr_ae (hs.mono fun _ hx ↦ finite_alias hx t),
    ← integral_tsum_of_summable_integral_norm hj hh]
  apply tsum_congr
  intro k
  rw [integral_const_mul,charFun_apply_real]
  rfl

end Histogram

end MathPapers.OneSidedSmoothing
