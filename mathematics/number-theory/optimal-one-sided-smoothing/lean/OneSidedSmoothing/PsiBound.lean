module

public import OneSidedSmoothing.PsiSecant

/-!
# The one-sided prime inequality and an explicit short-interval remainder
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

open Chebyshev

variable {x s u : ℝ} {ν : Measure ℝ} {p : ℝ → ℝ}

theorem Dilation.psi_bound (h : Dilation s ν) (hs : Side s) (hx : 5 ≤ x)
    (hb : ∀ᵐ r ∂ν, r ∈ Icc (1/2 : ℝ) 2) (hRH : RiemannHypothesis)
    (hi : Summable (mellinFee ν)) :
    2*π * (s*(psi x-x)) ≤ 2*π * (x*displacement ν + fixedError) +
      (√x+1) * ∑' i, mellinFee ν i := by
  have := h.prob
  have hx' : 1 < x := by linarith
  have hm := (h.secants hs hx' hRH).1
  have ht := integral_mono_ae (integrable_const (s*(psi x-x)))
    (((h.disp_int.const_mul x).add (integrable_const fixedError)).sub hm.re)
    ((hb.and h.side).mono fun _ hr ↦ hs.psi_pointwise hx hr.1 hr.2)
  change (∫ _ : ℝ, s*(psi x-x) ∂ν) ≤ ∫ r, x*|r-1| + fixedError - (secantSum x s r).re ∂ν at ht
  have ha : Integrable (fun r ↦ x*|r-1| + fixedError) ν := (h.disp_int.const_mul x).add (integrable_const _)
  have hj : Integrable (fun r ↦ (secantSum x s r).re) ν := hm.re
  rw [integral_sub ha hj,
    integral_add (h.disp_int.const_mul x) (integrable_const _),integral_const_mul x,
    show (∫ r, (secantSum x s r).re ∂ν) = (∫ r, secantSum x s r ∂ν).re from integral_re hm] at ht
  simp only [integral_const,probReal_univ,one_smul] at ht
  have hn := (abs_le.mp (Complex.abs_re_le_norm (∫ r, secantSum x s r ∂ν))).1
  have hp := mul_le_mul_of_nonneg_left (le_trans ht
    (sub_le_sub_left hn _)) (show (0 : ℝ) ≤ 2*π by positivity)
  unfold displacement
  linarith only [hp,h.secant_bound hs hx' hRH hi]

def rootX (u : ℝ) := exp (u/2)

def primeError (u : ℝ) := 2*π/rootX u * (psi (exp u) - exp u)

def remainder (u : ℝ) := (2*π*fixedError + u^2) / rootX u

theorem rootX_pos (u : ℝ) : 0 < rootX u := exp_pos _

theorem rootX_sq (u : ℝ) : rootX u ^2 = exp u := by
  rw [sq,rootX,← exp_add,add_halves]

theorem Dilation.primeError_le (h : Dilation s ν) (hs : Side s)
    (hx : 5 ≤ exp u) (hb : ∀ᵐ r ∂ν, r ∈ Icc (1/2 : ℝ) 2)
    (hRH : RiemannHypothesis) (hi : Summable (mellinFee ν))
    (hc : primeCost u ν ≤ u^2) : s * primeError u ≤ primeCost u ν + remainder u := by
  have hh := h.psi_bound hs hx hb hRH hi
  have ht := mul_nonneg (poleFactor_pos u).le (displacement_nonneg ν)
  have he : √(exp u) = rootX u := (exp_half u).symm
  rw [he] at hh
  have hq : (∑' i, mellinFee ν i) ≤ u^2 := by unfold primeCost at hc; linarith
  rw [primeError,div_mul_eq_mul_div,← mul_div_assoc, remainder,
    ← mul_div_cancel_right₀ (primeCost u ν) (rootX_pos u).ne',← add_div,
    div_le_div_iff_of_pos_right (rootX_pos u)]
  unfold primeCost poleFactor
  change _ ≤ (2*π*rootX u * displacement ν + _) * rootX u + _
  rw [← rootX_sq] at hh ⊢
  linarith only [hh,hq]

end Prime

end MathPapers.OneSidedSmoothing
