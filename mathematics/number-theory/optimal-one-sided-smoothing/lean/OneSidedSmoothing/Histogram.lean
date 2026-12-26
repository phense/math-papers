module

public import OneSidedSmoothing.AliasBound
public import OneSidedSmoothing.TailLaw

/-!
# Contractivity of histogram averaging for the singular Fourier cost
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


def evenKernel (μ : Measure ℝ) (t : ℝ) := kernel μ |t|

theorem even_integral {μ : Measure ℝ} (hi : FiniteCost μ) :
    Integrable (evenKernel μ) ∧ (∫ t, evenKernel μ t) = 2*J μ := by
  have hh := hi.integrable_indicator measurableSet_Ioi
  have he : Integrable (evenKernel μ) := by
    refine (hh.add hh.comp_neg).congr ?_
    filter_upwards [ae_ne_zero] with t ht
    rcases ht.lt_or_gt with h | h
    · simp [Set.indicator,h,h.not_gt,evenKernel,abs_of_neg h]
    · simp [Set.indicator,h,h.not_gt,evenKernel,abs_of_pos h]
  refine ⟨he,?_⟩
  rw [integral_even_half he (fun t ↦ by simp [evenKernel]),J]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hx ↦ by rw [evenKernel,abs_of_pos hx]

theorem even_formula (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    evenKernel μ t = ‖charFun μ t‖ / |t| - (if |t| ≤ 1 then 1 else 0) / |t| := by
  have he : ‖charFun μ |t|‖ = ‖charFun μ t‖ := by
    rcases le_or_gt 0 t with ht|ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht,charFun_neg,Complex.norm_conj]
  rw [evenKernel,kernel,he,sub_div]

variable {μ : Measure ℝ} {d : ℝ} {N : ℕ}

theorem mix_formula (h : LawAt μ d) (hd : 0 < d)
    (hi : Integrable (fun x ↦ x^2) μ) {t : ℝ} (ht : t ≠ 0) :
    evenKernel (mixUniform μ d) t =
      ‖defect μ t‖/(d*t^2) - (if |t| ≤ 1 then 1 else 0)/|t| := by
  have := (h.mix_law hd hi).1
  rw [even_formula,h.mix_modulus hd ht,defect]

theorem rounded_law (h : LawAt μ d) (hs : ∀ᵐ x ∂μ, x ∈ Ico (0:ℝ) N) :
    LawAt (grid N (rounded μ)) d := by
  have := h.1
  have hh := (rounded_weights hs).law
  rwa [rounded_mean hs,h.2.2.2] at hh

theorem rounded_fold (h : LawAt μ d) (hd : 0 < d)
    (hi : Integrable (fun x ↦ x^2) μ) (hs : ∀ᵐ x ∂μ, x ∈ Ico (0:ℝ) N)
    {t : ℝ} (ht : t ∈ Ioc (-π) π) (hne : t ≠ 0) :
    0 ≤ fold (evenKernel (mixUniform μ d) -
      evenKernel (mixUniform (grid N (rounded μ)) d)) t := by
  have := h.1
  have hd' := denom_pos ht hne
  have he (k : ℤ) :
      (evenKernel (mixUniform μ d) - evenKernel (mixUniform (grid N (rounded μ)) d))
        (freq t k) =
        factor (freq t k) * (‖defect μ (freq t k)‖ -
          ‖defect (grid N (rounded μ)) t‖)/(d * denom t) := by
    have hk := freq_nonzero ht hne k
    rw [Pi.sub_apply,mix_formula h hd hi hk,
      mix_formula (rounded_law h hs) hd (integrable_grid _) hk,sub_sub_sub_cancel_right,
      factor_freq ht hne,defect,defect,defect,(rounded_weights hs).periodic]
    field_simp
  rw [fold]
  simp only [he]
  rw [tsum_div_const]
  exact div_nonneg (alias_nonneg hs t) (by positivity)

/-- The normalized survival law of the rounded lengths has no larger cost.
The division by the unchanged first moment is essential. -/
theorem contraction (h : LawAt μ d) (hd : 0 < d)
    (hi : Integrable (fun x ↦ x^2) μ) (hs : ∀ᵐ x ∂μ, x ∈ Ico (0:ℝ) N) :
    J (mixUniform (grid N (rounded μ)) d) ≤ J (mixUniform μ d) := by
  obtain ⟨hi₁,he₁⟩ := even_integral (h.mix_finite hd hi)
  obtain ⟨hi₂,he₂⟩ := even_integral ((rounded_law h hs).mix_finite hd (integrable_grid _))
  have hh := positive_band (hi₁.sub hi₂) (fun _ ht hn ↦ rounded_fold h hd hi hs ht hn)
  rw [integral_sub' hi₁ hi₂,he₁,he₂] at hh
  linarith

end Histogram

end MathPapers.OneSidedSmoothing
