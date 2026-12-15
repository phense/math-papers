module

public import OneSidedSmoothing.LogKernel

/-!
# A uniform three-term expansion in logarithmic scale
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {μ : Measure ℝ} {a M h : ℝ}

theorem model_change (μ : Measure ℝ) (hh : 0 < h) :
    (∫ y in Ici 1, model (amplitude μ) h y) =
      ∫ t in Ioi h, shifted μ h t + stepCharge h t := by
  let G (t : ℝ) := shifted μ h t + stepCharge h t
  have he : EqOn (model (amplitude μ) h) (fun y ↦ h*G (h*y)) (Ioi 1) := by
    intro y hy
    have hy' := zero_lt_one.trans (mem_Ioi.mp hy)
    have ht : h < h*y := by nlinarith [mem_Ioi.mp hy]
    simp only [model,amplitude,G,shifted,logKernel,kernel, log_mul hh.ne' hy'.ne',stepCharge]
    by_cases h1 : h*y ≤ 1
    · rw [indicator_of_mem (show h*y ∈ Ioc h 1 from ⟨ht,h1⟩),ite_eq_left h1,
        log_mul hh.ne' hy'.ne']
      field_simp
      ring
    · rw [indicator_of_notMem (show h*y ∉ Ioc h 1 from fun hn ↦ h1 hn.2),ite_eq_right h1]
      field_simp
      ring
  rw [integral_Ici_eq_integral_Ioi,setIntegral_congr_fun measurableSet_Ioi he,
    integral_const_mul,integral_comp_mul_left_Ioi G 1 hh,mul_one,smul_eq_mul,
    mul_inv_cancel_left₀ hh.ne']

theorem Test.model_expansion (hf : Test (amplitude μ) M) (hμ : LawAt μ a)
    (hh : 0 < h) (hh' : h ≤ 1) :
    |(∫ y in Ici 1, model (amplitude μ) h y) -
      ((log h)^2/2 - log h * J μ + K μ)| ≤ M*h := by
  obtain ⟨hi,he⟩ := hf.shifted_integral hμ h
  obtain ⟨hj,hr⟩ := step_integral hh hh'
  have hu := hi.mono_set (Ioi_subset_Ioi hh.le)
  have hl := hi.mono_set (show Ioc 0 h ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  rw [← Ioc_union_Ioi_eq_Ioi hh.le,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hl hu] at he
  rw [model_change μ hh, integral_add hu hj,hr]
  rw [show (∫ t in Ioi h, shifted μ h t) + log h ^ 2 / 2 -
      (log h ^ 2 / 2 - log h * J μ + K μ) = -(∫ t in Ioc 0 h, shifted μ h t) by linarith,
      abs_neg]
  exact hf.near_threshold hh hh'

def mainSum (μ : Measure ℝ) (h : ℝ) :=
  (log h)^2 - 2*log h*J μ + 2*K μ + spectralConstant

def allowance (M h : ℝ) := errorConstant * M * h^((3:ℝ)⁻¹) + 2*M*h

/-- The uniform estimate includes the entire constant term and is
independent of RH. It is valid for varying laws and varying bounds M. -/
theorem Test.expansion (hf : Test (amplitude μ) M) (hμ : LawAt μ a)
    (hh : 0 < h) (hh' : h ≤ 1) :
    Summable (fee (amplitude μ) h) ∧
    |spectral (amplitude μ) h - mainSum μ h| ≤ allowance M h := by
  obtain ⟨hi,hs⟩ := hf.spectral_estimate hh hh'
  have he := hf.model_expansion hμ hh hh'
  refine ⟨hi,?_⟩
  rw [abs_le] at hs he
  rw [mainSum,allowance,abs_le]
  constructor <;> linarith [hs.1,hs.2,he.1,he.2]

end Prime

end MathPapers.OneSidedSmoothing
