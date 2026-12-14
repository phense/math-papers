module

public import VonKochPrimeError.Multiplier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A one-sided test for a bounded function with no main term

The multiplier vanishes at zero. Thus the pole of the prime series
cancels, and either sign of the measured quantity can be used.
The function may have jumps, including at the sampling points.
-/

@[expose] public section
open Real Set Filter MeasureTheory
open MathPapers.LindelofHypothesis

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

private lemma extend_exp {g : ℝ → ℝ} {α C A : ℝ} (ha : 0 < α)
    (hb : ∀ t, 0 ≤ t → |g t| ≤ A)
    (hu : ∀ᶠ t : ℝ in atTop, g t ≤ C * exp (-α*t)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, 0 ≤ t → g t ≤ B * exp (-α*t) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp hu
  let B := max 0 (max C (A * exp (α*T)))
  refine ⟨B,le_max_left ..,fun t ht => ?_⟩
  rcases le_total T t with h|h
  · exact (hT t h).trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_left ..)) (exp_pos _).le)
  have hA := (abs_nonneg _).trans (hb t ht)
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  exact (mul_le_mul ((le_abs_self _).trans (hb t ht)) (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left h ha.le)) (exp_pos _).le hA).trans
      (le_max_of_le_right (le_max_right ..))

/-- The nonzero multiplier of a bounded measured function rules out
a zero even if only an upper bound is available for that function. -/
theorem hidden_of_upper {K : ℂ → ℂ} {g : ℝ → ℝ} {α A C : ℝ}
    (ha : 0 < α) (ha' : α ≤ 1/2) (hm : Measurable g)
    (hb : ∀ t, 0 ≤ t → |g t| ≤ A) (hk₀ : K 0 = 0)
    (hk : ∀ w : ℂ, -α < w.re → AnalyticAt ℂ K w)
    (hl : ∀ w : ℂ, 0 < w.re → laplace g w = K w * primeContinuation (1+w))
    (hu : ∀ᶠ t : ℝ in atTop, g t ≤ C * exp (-α*t))
    {z : ℂ} (hz : -α < z.re) (hr : z.re < 0) (hζ : riemannZeta (1+z) = 0) :
    K z = 0 := by
  obtain ⟨B,hB,h⟩ := extend_exp ha hb hu
  let f (t : ℝ) := B * exp (-α*t) - g t
  have hf : Measurable f := Measurable.sub (by fun_prop) hm
  have hn : ∀ t, 0 ≤ t → 0 ≤ f t := fun t ht => sub_nonneg.mpr (h t ht)
  have hi (σ : ℝ) (hs : 0 < σ) :
      IntegrableOn (fun t => f t * exp (-σ*t)) (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0).const_mul (B+A)).mono' ?_ ?_
    · exact (hf.mul (by fun_prop)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn t ht.le) (exp_pos _).le)]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    have hh := mul_le_of_le_one_right hB (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) ht.le))
    unfold f
    linarith [(abs_le.mp (hb t ht.le)).1]
  refine hidden_zero (C := B) ha' hk hf hn hi (fun w hw => ?_) hz hr hζ
  have hw' : 0 < (w+α).re := by simp; linarith
  have he (t : ℝ) : (f t:ℂ)*Complex.exp (-w*t) =
      (B:ℂ)*Complex.exp (-(w+α)*t) - (g t:ℂ)*Complex.exp (-w*t) := by
    simp only [f,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,
      sub_mul,mul_assoc,← Complex.exp_add]
    ring_nf
  have hj : IntegrableOn (fun t : ℝ => Complex.exp (-(w+α)*t)) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by rw [Complex.neg_re]; exact neg_neg_of_pos hw' : (-(w+α)).re < 0) 0
  have hl' := hl w hw
  unfold laplace at hl'
  simp_rw [he]
  rw [integral_sub (hj.const_mul (B:ℂ)) (laplace_integrable hm hb hw),integral_const_mul,
    exp_integral hw',hl',deficit_eq (by intro h; simp [h] at hw),hk₀]
  ring

end
end MathPapers.VonKochPrimeError.Single
