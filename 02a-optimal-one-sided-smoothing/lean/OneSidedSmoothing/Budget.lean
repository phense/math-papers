module

public import OneSidedSmoothing.SpectralTest

/-!
# A coercive lower bound for arbitrary laws in the logarithmic model
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

/-- A convergent zero sum is required when the real-valued budget is used. -/
def budget (u h a : ℝ) (μ : Measure ℝ) := u*a + spectral (amplitude μ) h

def baseline (u h : ℝ) := u + (log h)^2 - 2*log h*seriesValue + spectralConstant

def gap (μ : Measure ℝ) (a : ℝ) := J μ - (seriesValue - log a)

def penalty (μ : Measure ℝ) (a : ℝ) := (√a - 1)^2 + gap μ a

def loss (u h b M : ℝ) := (u+2*log h)^2 / (-log h) + u*b + allowance M h

variable {μ ν : Measure ℝ} {a b M h u z : ℝ} {p : ℝ → ℝ}

theorem spectral_mono (hν : Summable (fee (amplitude ν) h))
    (hμ : Summable (fee (amplitude μ) h))
    (hle : ∀ t, amplitude ν t ≤ amplitude μ t) :
    spectral (amplitude ν) h ≤ spectral (amplitude μ) h := by
  apply hν.tsum_le_tsum _ hμ
  intro i
  exact mul_le_mul_of_nonneg_left (hle _) (by positivity)

theorem spectral_nonneg (μ : Measure ℝ) (h : ℝ) :
    0 ≤ spectral (amplitude μ) h := by
  apply tsum_nonneg
  intro i
  unfold fee amplitude
  positivity

theorem gap_nonneg (hμ : LawAt μ a) (ha : 0 < a) (hi : FiniteCost μ) :
    0 ≤ gap μ a := by
  obtain ⟨p,hp⟩ := exists_best
  have hh := (hp.solution ha hμ).1
  rw [extendedJ, ite_eq_left hi, EReal.coe_le_coe_iff, ← hp.series_eq] at hh
  exact sub_nonneg.mpr hh

theorem tangent_sqrt (ha : 0 < a) :
    (√a - 1)^2 ≤ a - 1 - log a := by
  have hl := log_le_sub_one_of_pos (sqrt_pos_of_pos ha)
  rw [log_sqrt ha.le] at hl
  nlinarith [sq_sqrt ha.le]

theorem width_penalty (ha : 0 < a) (hz : 0 < z) (hu : 2*z ≤ u) :
    z * (√a - 1)^2 - (u-2*z)^2/z ≤ u*(a-1) - 2*z*log a := by
  have hd : 2*(√a-1) ≤ a-1 := by nlinarith [sq_sqrt ha.le, sq_nonneg (√a-1)]
  have hs : -(u-2*z)^2/z ≤ z*(√a-1)^2 + 2*(u-2*z)*(√a-1) := by
    rw [div_le_iff₀ hz]
    nlinarith only [sq_nonneg (z*(√a-1)+(u-2*z))]
  rw [neg_div] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left (tangent_sqrt ha) hz.le]

/-- Smoothing a competitor incurs a known cost at the pole. Every
individual zero fee can only go down. The unsmoothed law may have
infinite J or K and need not have an absolutely continuous component. -/
theorem budget_lower (hμ : LawAt μ a) (hs : Summable (fee (amplitude μ) h))
    (hh : 0 < h) (hh' : h < 1) (hu : 2*(-log h) ≤ u)
    (hb : 0 < b) (hM : 1 ≤ M) (ha : a+b ≤ M) (hd : 2/b ≤ M) :
    ∃ ν, LawAt ν (a+b) ∧ Test (amplitude ν) M ∧
      (∀ x, surv μ x ≤ surv ν x) ∧ (∀ t, amplitude ν t ≤ amplitude μ t) ∧
      baseline u h + (-log h)*penalty ν (a+b) + 2*K ν - loss u h b M ≤ budget u h a μ := by
  obtain ⟨ν,hν,hf,ho,hle⟩ := mollify hμ hb hM ha hd
  refine ⟨ν,hν,hf,ho,hle,?_⟩
  have hz := neg_pos.mpr (log_neg hh hh')
  have ha' := add_pos_of_nonneg_of_pos (mean_nonneg hμ) hb
  obtain ⟨ht,he⟩ := hf.expansion hν hh hh'.le
  have hw := width_penalty ha' hz hu
  rw [show u-2*(-log h) = u+2*log h by ring] at hw
  have hg := mul_nonneg hz.le (gap_nonneg hν ha' (hf.finite hν))
  rw [abs_le,mainSum] at he
  unfold baseline penalty budget loss gap
  unfold gap at hg
  linarith only [hw,hg,he.1,spectral_mono ht hs hle]

end Prime

end MathPapers.OneSidedSmoothing
