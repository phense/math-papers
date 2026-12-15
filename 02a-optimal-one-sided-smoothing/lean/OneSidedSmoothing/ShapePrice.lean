module

public import OneSidedSmoothing.LogGain
public import OneSidedSmoothing.LogScale
public import OneSidedSmoothing.WidthPrecision
public import OneSidedSmoothing.KSeries

/-!
# The exact separation of width and shape at the next order
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {p : ℝ → ℝ} {μ ν : Measure ℝ} {a L u : ℝ}

def secondMain (u : ℝ) := sharpMain u - (drift u)^2/(2*u)

def strength (p : ℝ → ℝ) (u a : ℝ) := Z u - log a + log (first (smooth p))

def shapeChange (p : ℝ → ℝ) (L : ℝ) (ν : Measure ℝ) :=
  L*(J ν - J (law (smooth p))) + (K ν - K (law (smooth p)))

def ShapeLower (p : ℝ → ℝ) (b : ℝ) :=
  ∀ᶠ L : ℝ in atTop, ∀ {ν : Measure ℝ}, LawAt ν (first (smooth p)) →
    FiniteCost ν → IntegrableOn (logKernel ν) (Ioi 0) → b ≤ L*shapeChange p L ν

def ShapeUpper (p : ℝ → ℝ) (b : ℝ) :=
  ∃ M : ℝ, ∀ᶠ L : ℝ in atTop, ∃ ν : Measure ℝ, LawAt ν (first (smooth p)) ∧
    (∀ᵐ y ∂ν, y ∈ Icc (0:ℝ) 1) ∧ Test (amplitude ν) M ∧ L*shapeChange p L ν ≤ b

theorem shape_lower_bound (hp : Best p) : ShapeLower p (-logSlack p) := by
  filter_upwards [eventually_ge_atTop (2000000000000:ℝ)] with L hL
  intro ν hn fn kn
  have hh : 0 < L := by linarith
  have hx := weighted_shape hp hn fn kn hL
  rw [← div_le_iff₀' hh,neg_div,shapeChange]
  exact le_trans (by linarith only [mul_nonneg hh.le (sub_nonneg.mpr (hp.optimal hn fn))]) hx

theorem shapeConstant_unscaled (hp : Best p) :
    shapeConstant = K (law (smooth p)) + log (first (smooth p))*J (law (smooth p))
      + (log (first (smooth p)))^2/2 := by
  rw [shapeConstant_eq hp, optimizer,one_div,
    (dilate_K (inv_pos.mpr hp.1.smooth_window.first_pos) hp.1.smooth_window.finite
      (smooth_log_integrable hp.1)).2,log_inv]
  ring

theorem separate_forward (hp : Best p) (hu : 0 < u) (ha : 0 < a) (fn : FiniteCost ν)
    (kn : IntegrableOn (logKernel ν) (Ioi 0)) :
    u*a + mainSum (dilate (a/first (smooth p)) ν) (scale u) - secondMain u =
      widthCost u a + 2 * shapeChange p (strength p u a) ν := by
  have hm := hp.1.smooth_window.first_pos
  have hs := div_pos ha hm
  rw [mainSum,secondMain,sharpMain,widthCost,strength,shapeChange,log_scale hu,
    (dilate_K hs fn kn).2,(finiteCost_dilate_and_value hs fn).2,
    log_div ha.ne' hm.ne',shapeConstant_unscaled hp,hp.series_eq,optimalValue]
  ring

theorem separate_backward (hp : Best p) (hu : 0 < u) (ha : 0 < a) (fm : FiniteCost μ)
    (km : IntegrableOn (logKernel μ) (Ioi 0)) :
    u*a + mainSum μ (scale u) - secondMain u = widthCost u a +
      2 * shapeChange p (strength p u a) (dilate (first (smooth p)/a) μ) := by
  have hs := div_pos hp.1.smooth_window.first_pos ha
  have he := separate_forward hp hu ha (finiteCost_dilate_and_value hs fm).1
    (dilate_K hs fm km).1
  rwa [← inv_div,dilate_inverse hs] at he

end Prime

end MathPapers.OneSidedSmoothing
