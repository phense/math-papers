module

public import OneSidedSmoothing.Quadratic

/-!
# An absolutely convergent series for the exact optimal constant
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

/-- No optimization or opaque optimizer occurs on the right. -/
def approximation (n : ℕ) : ℝ := optimalValue (iterate n).1

def increment (n : ℕ) : ℝ := approximation (n+1) - approximation n

def seriesValue : ℝ := approximation 0 + ∑' n, increment n

variable {p : ℝ → ℝ}

theorem Best.value_le (hp : Best p) {s : ℝ → ℝ} (hs : Window s) :
    optimalValue p ≤ optimalValue s := by
  obtain ⟨hl, hf, he⟩ := hs.optimizer_law (a := 1) zero_lt_one
  have hh := (hp.solution zero_lt_one hl).1
  simpa only [extendedJ, ite_eq_left hf, he, log_one,sub_zero,EReal.coe_le_coe_iff] using hh

theorem Best.approximation_error (hp : Best p) (n : ℕ) :
    approximation n - optimalValue p ∈ Icc 0 (18000000000 * rate^n) := by
  have hs := (iterate n).2
  refine ⟨sub_nonneg.mpr (hp.value_le hs),?_⟩
  have hd := hp.smooth_difference hs (hs.first_uniform (iterate_bound n))
  have hi := hp.interior_upper hs.smooth_window
  change approximation n - optimalValue p ≤ _ at hi
  linarith [hp.iteration_bound n]

theorem Best.approximation_limit (hp : Best p) :
    Tendsto approximation atTop (𝓝 (optimalValue p)) := by
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one rate_pos.le rate_lt).const_mul 18000000000
  rw [mul_zero] at hh
  have he := squeeze_zero (fun n ↦ (hp.approximation_error n).1)
    (fun n ↦ (hp.approximation_error n).2) hh
  simpa only [sub_add_cancel,zero_add] using he.add_const (optimalValue p)

theorem increment_summable : Summable increment := by
  obtain ⟨p,hp⟩ := exists_best
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one rate_pos.le rate_lt).mul_left 18000000000) (fun n ↦ ?_)
  rw [Real.norm_eq_abs,abs_le,increment]
  obtain ⟨h0,h1⟩ := hp.approximation_error n
  obtain ⟨h2,h3⟩ := hp.approximation_error (n+1)
  have he : rate^(n+1) ≤ rate^n := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg rate_pos.le _) rate_lt.le
  constructor <;> linarith

theorem Best.series_eq (hp : Best p) : seriesValue = optimalValue p := by
  have hh : HasSum increment (optimalValue p - approximation 0) := by
    rw [increment_summable.hasSum_iff_tendsto_nat]
    simp only [increment, Finset.sum_range_sub]
    exact hp.approximation_limit.sub_const _
  rw [seriesValue,hh.tsum_eq]
  ring

/-- An exact value, an absolute convergence proof and a geometric error
bound, with no numerical or existence premise. -/
theorem exact_series :
    J₀ = (seriesValue : EReal) ∧ Summable (fun n ↦ |increment n|) ∧
    ∀ n : ℕ, approximation n - seriesValue ∈ Icc 0 (18000000000 * rate^n) := by
  obtain ⟨p,hp⟩ := exists_best
  rw [hp.series_eq]
  refine ⟨?_,?_,hp.approximation_error⟩
  · simpa only [J₀,log_one,sub_zero] using hp.minimum_eq zero_lt_one
  · simpa only [Real.norm_eq_abs] using increment_summable.norm

end MathPapers.OneSidedSmoothing
