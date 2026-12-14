module

public import VonKochPrimeError.SingleWindow
public import VonKochPrimeError.SinglePoles
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Laplace transform of the squared ramp difference

A translation multiplies the transform of the ramp by an exponential.
The resulting multiplier is analytic at the origin and has no zero in
the open strip where a zero of zeta would have to be detected.
-/

@[expose] public section
open Real Set Filter MeasureTheory
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

def multiplier (P : ℝ) (z : ℂ) : ℂ :=
  2 * dslope (fun w : ℂ => 1 - Complex.exp (-w * P)) 0 z / ((z+1)*(z+2))

theorem multiplier_eq (P : ℝ) {z : ℂ} (hz : z ≠ 0) :
    multiplier P z = (1-Complex.exp (-z*P)) * (2/(z*(z+1)*(z+2))) := by
  rw [multiplier,dslope_of_ne _ hz,slope_def_field]
  simp only [neg_zero,zero_mul,Complex.exp_zero,sub_self,sub_zero,div_eq_mul_inv,mul_inv]
  ring

theorem multiplier_zero (P : ℝ) : multiplier P 0 = P := by
  have he : HasDerivAt (fun w : ℂ => 1 - Complex.exp (-w * P)) P 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).neg.mul_const (P:ℂ)).cexp.const_sub 1)
  rw [multiplier,dslope_same,he.deriv]
  ring

private lemma nonzero {z : ℂ} (hz : -(1/2) < z.re) : z+1 ≠ 0 ∧ z+2 ≠ 0 := by
  constructor <;> intro he <;> have h := congrArg Complex.re he <;> simp at h <;> linarith

theorem multiplier_analytic (P : ℝ) {z : ℂ} (hz : -(1/2) < z.re) :
    AnalyticAt ℂ (multiplier P) z := by
  have hh : AnalyticAt ℂ (fun w : ℂ => 1 - Complex.exp (-w * P)) z := by fun_prop
  exact (analyticAt_const.fun_mul (hh.dslope 0)).fun_div (by fun_prop)
    (mul_ne_zero (nonzero hz).1 (nonzero hz).2)

theorem multiplier_visible {P : ℝ} (hp : 0 < P) {z : ℂ} (hz : -(1/2) < z.re) (hr : z.re < 0) :
    multiplier P z ≠ 0 := by
  have hn : z ≠ 0 := fun h => by simp [h] at hr
  have he : 1 ≠ Complex.exp (-z*P) := by
    intro he
    have hh := congrArg norm he
    rw [norm_one,Complex.norm_exp,eq_comm,Real.exp_eq_one_iff] at hh
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,mul_zero,
      sub_zero] at hh
    exact (mul_pos (neg_pos.mpr hr) hp).ne' hh
  rw [multiplier_eq P hn]
  exact mul_ne_zero (sub_ne_zero.mpr he) (div_ne_zero (by norm_num)
    (mul_ne_zero (mul_ne_zero hn (nonzero hz).1) (nonzero hz).2))

def laplace (h : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0:ℝ), (h t:ℂ) * Complex.exp (-z*t)

lemma laplace_integrable {h : ℝ → ℝ} (hm : Measurable h) {B : ℝ}
    (hb : ∀ t : ℝ, 0 ≤ t → |h t| ≤ B) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t => (h t:ℂ) * Complex.exp (-z*t)) (Ioi (0:ℝ)) := by
  have hi := (integrableOn_exp_mul_complex_Ioi (show (-z).re < 0 by simpa) 0).norm.const_mul B
  refine hi.mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.measurable.comp hm).mul
      (show Measurable (fun t : ℝ => Complex.exp (-z*t)) by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb t ht.le) (norm_nonneg _)

/-- Support to the right of zero lets us translate on the full real line. -/
theorem laplace_translate_right {h : ℝ → ℝ} (hh : ∀ t < 0, h t = 0)
    {b : ℝ} (hb : 0 ≤ b) (z : ℂ) :
    laplace (fun t => h (t-b)) z = Complex.exp (-z*b) * laplace h z := by
  have hs : ∀ t ∉ Ici (0:ℝ), (h (t-b):ℂ)*Complex.exp (-z*t) = 0 := by
    intro t ht
    rw [hh _ (sub_neg.mpr ((not_le.mp ht).trans_le hb)),Complex.ofReal_zero,zero_mul]
  have hs' : ∀ t ∉ Ici (0:ℝ), (h t:ℂ)*Complex.exp (-z*t) = 0 := by
    intro t ht
    rw [hh _ (not_le.mp ht),Complex.ofReal_zero,zero_mul]
  rw [laplace,laplace,← integral_Ici_eq_integral_Ioi,
    ← integral_Ici_eq_integral_Ioi (x := (0:ℝ)) (f := fun t => (h t:ℂ)*Complex.exp (-z*t)),
    setIntegral_eq_integral_of_forall_compl_eq_zero hs,
    setIntegral_eq_integral_of_forall_compl_eq_zero hs',
    ← integral_sub_right_eq_self (fun t : ℝ => (h t:ℂ) * Complex.exp (-z*t)) b,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [mul_left_comm,← Complex.exp_add,Complex.ofReal_sub]
  congr 2
  ring


theorem laplace_translate {h : ℝ → ℝ} (hh : ∀ t ≤ 0, h t = 0)
    {b : ℝ} (hb : 0 ≤ b) (z : ℂ) :
    laplace (fun t => h (t-b)) z = Complex.exp (-z*b) * laplace h z :=
  laplace_translate_right (fun t ht => hh t ht.le) hb z

lemma exp_integral {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Ioi (0:ℝ), Complex.exp (-z*t) = 1/z := by
  rw [integral_exp_mul_complex_Ioi (by simpa using hz : (-z).re < 0)]
  simp

lemma laplace_ramp {z : ℂ} (hz : 0 < z.re) :
    laplace ramp z = 2/(z*(z+1)*(z+2)) := by
  have hz' : z ≠ 0 := fun h => by simp [h] at hz
  have h₁ : 0 < (z+1).re := by simp; linarith
  have h₂ : 0 < (z+2).re := by simp; linarith
  have hi {w : ℂ} (hw : 0 < w.re) :
      IntegrableOn (fun t : ℝ => Complex.exp (-w*t)) (Ioi (0:ℝ)) :=
    integrableOn_exp_mul_complex_Ioi (by simpa using hw : (-w).re < 0) 0
  have he : laplace ramp z = ∫ t in Ioi (0:ℝ), Complex.exp (-z*t) -
      2 * Complex.exp (-(z+1)*t) + Complex.exp (-(z+2)*t) := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    have hu := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
    have h₁ : Complex.exp (-(z+1)*t) =
        Complex.exp (-z*t) * Complex.exp (-(t:ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have h₂ : Complex.exp (-(z+2)*t) =
        Complex.exp (-z*t) * Complex.exp (-(t:ℂ))^2 := by
      rw [sq,← Complex.exp_add,← Complex.exp_add]
      congr 1
      ring
    simp only [ramp,max_eq_right (sub_nonneg.mpr hu),Complex.ofReal_pow,Complex.ofReal_sub,
      Complex.ofReal_one,Complex.ofReal_exp,Complex.ofReal_neg,h₁,h₂]
    ring
  obtain ⟨hn₁,hn₂⟩ := nonzero (show -(1/2) < z.re by linarith)
  have hj : IntegrableOn (fun t : ℝ => Complex.exp (-z*t) - 2*Complex.exp (-(z+1)*t))
      (Ioi 0) := (hi hz).sub ((hi h₁).const_mul 2)
  rw [he,integral_add hj (hi h₂),
    integral_sub (hi hz) ((hi h₁).const_mul 2),integral_const_mul,
    exp_integral hz,exp_integral h₁,exp_integral h₂]
  field_simp
  ring

/-- The window seen as a function of the distance since log p. -/
def response (P t : ℝ) : ℝ := ramp t - ramp (t-P)

theorem response_bounds {P : ℝ} (hp : 0 < P) (t : ℝ) :
    0 ≤ response P t ∧ response P t ≤ 1 :=
  ⟨sub_nonneg.mpr (ramp_monotone (by linarith : t-P ≤ t)),
    (sub_le_self _ (ramp_nonneg _)).trans (ramp_le_one _)⟩

lemma response_zero {P t : ℝ} (hp : 0 < P) (ht : t ≤ 0) : response P t = 0 := by
  rw [response,ramp_zero ht,ramp_zero (by linarith),sub_zero]

lemma response_continuous (P : ℝ) : Continuous (response P) := by
  have h : Continuous ramp := continuous_iff_continuousAt.mpr fun t => (ramp_deriv t).continuousAt
  exact h.sub (h.comp (continuous_id.sub continuous_const))

theorem laplace_response {P : ℝ} (hp : 0 < P) {z : ℂ} (hz : 0 < z.re) :
    laplace (response P) z = multiplier P z := by
  have h : Continuous ramp := continuous_iff_continuousAt.mpr fun t => (ramp_deriv t).continuousAt
  have he : laplace (response P) z = laplace ramp z - laplace (fun t => ramp (t-P)) z := by
    have hi (x : ℝ) : |ramp x| ≤ 1 := (abs_of_nonneg (ramp_nonneg _)).le.trans (ramp_le_one _)
    unfold laplace response
    simp only [Complex.ofReal_sub,sub_mul]
    exact integral_sub (laplace_integrable h.measurable (fun _ _ => hi _) hz)
      (laplace_integrable ((h.comp (continuous_id.sub continuous_const)).measurable)
        (fun _ _ => hi _) hz)
  rw [he,laplace_translate (fun _ => ramp_zero) hp.le,laplace_ramp hz,
    multiplier_eq P (show z ≠ 0 from fun e => by simp [e] at hz)]
  ring

end
end MathPapers.VonKochPrimeError.Single
