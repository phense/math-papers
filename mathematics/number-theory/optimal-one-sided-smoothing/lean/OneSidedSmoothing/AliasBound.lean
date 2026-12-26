module

public import OneSidedSmoothing.Periodize
public import OneSidedSmoothing.RoundLaw

/-!
# Comparison of the weighted norms on every nonzero frequency class
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


def denom (t : ℝ) : ℝ := ‖1-wave t 1‖^2

theorem freq_nonzero {t : ℝ} (ht : t ∈ Ioc (-π) π) (hne : t ≠ 0) (k : ℤ) :
    freq t k ≠ 0 := by
  by_cases hk : k = 0
  · simpa [freq,hk]
  have hb : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
  intro he
  have ha : |t| ≤ π := abs_le.mpr ⟨ht.1.le,ht.2⟩
  rw [sub_eq_zero.mp he,abs_mul,abs_of_pos (by positivity : 0 < 2*π)] at ha
  nlinarith [pi_pos]

theorem factor_freq {t : ℝ} (ht : t ∈ Ioc (-π) π) (hne : t ≠ 0) (k : ℤ) :
    factor (freq t k) = denom t / (freq t k)^2 := by
  have hw : wave (freq t k) 1 = wave t 1 := by simpa using freq_periodic t k 1
  rw [factor,ite_eq_right (freq_nonzero ht hne k),hw,denom]

theorem denom_pos {t : ℝ} (ht : t ∈ Ioc (-π) π) (hne : t ≠ 0) : 0 < denom t := by
  apply lt_of_le_of_ne (sq_nonneg _)
  intro h
  have he : denom t = 0 := h.symm
  have hh := partition_unity t
  simp [factor_freq ht hne,he] at hh

def defect (μ : Measure ℝ) (t : ℝ) := 1-charFun μ t

theorem defect_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    ‖defect μ t‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by rw [norm_one]; linarith [norm_charFun_le_one (μ := μ) t])

variable {N : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem sum_norms (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    Summable fun k : ℤ ↦ factor (freq t k) * ‖defect μ (freq t k)‖ := by
  refine ((factor_summable t).mul_right 2).of_nonneg_of_le
    (fun k ↦ mul_nonneg (factor_nonneg _) (norm_nonneg _)) ?_
  exact fun k ↦ mul_le_mul_of_nonneg_left (defect_bound _ _) (factor_nonneg _)

theorem average_defect (hs : ∀ᵐ x ∂μ, x ∈ Ico (0:ℝ) N) (t : ℝ) :
    defect (grid N (rounded μ)) t =
      ∑' k : ℤ, (factor (freq t k):ℂ) * defect μ (freq t k) := by
  have hu : Summable (fun k : ℤ ↦ (factor (freq t k):ℂ)) :=
    (factor_summable t).of_norm_bounded fun k ↦ by
      rw [Complex.norm_real,Real.norm_of_nonneg (factor_nonneg _)]
  have hv : Summable (fun k : ℤ ↦ (factor (freq t k):ℂ) * charFun μ (freq t k)) := by
    refine (factor_summable t).of_norm_bounded fun k ↦ ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (factor_nonneg _)]
    exact mul_le_of_le_one_right (factor_nonneg _) (norm_charFun_le_one _)
  simp only [defect,rounded_alias hs,mul_sub,mul_one,hu.tsum_sub hv,
    ← Complex.ofReal_tsum,partition_unity,Complex.ofReal_one]

theorem average_bound (hs : ∀ᵐ x ∂μ, x ∈ Ico (0:ℝ) N) (t : ℝ) :
    ‖defect (grid N (rounded μ)) t‖ ≤
      ∑' k : ℤ, factor (freq t k) * ‖defect μ (freq t k)‖ := by
  have hh : Summable (fun k : ℤ ↦ ‖(factor (freq t k):ℂ) * defect μ (freq t k)‖) := by
    simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (factor_nonneg _)]
    exact sum_norms μ t
  rw [average_defect hs]
  simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (factor_nonneg _)]
    using norm_tsum_le_tsum_norm hh

theorem alias_nonneg (hs : ∀ᵐ x ∂μ, x ∈ Ico (0:ℝ) N) (t : ℝ) :
    0 ≤ ∑' k : ℤ, factor (freq t k) *
      (‖defect μ (freq t k)‖ - ‖defect (grid N (rounded μ)) t‖) := by
  simp only [mul_sub,(sum_norms μ t).tsum_sub ((factor_summable t).mul_right _),
    tsum_mul_right,partition_unity,one_mul]
  exact sub_nonneg.mpr (average_bound hs t)

end Histogram

end MathPapers.OneSidedSmoothing
