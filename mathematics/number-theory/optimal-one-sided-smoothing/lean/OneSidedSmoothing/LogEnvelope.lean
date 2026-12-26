module

public import OneSidedSmoothing.LogMoment
public import OneSidedSmoothing.Exterior

/-!
# Uniform domination of the radial comparison at zero and infinity
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace LogModulus

open LogEnergy

variable {p : ℝ → ℝ} {t r : ℝ}

/-- The error of the sine approximation is quadratic, uniformly
for the unit-interval laws. -/
theorem imag_lower (hp : Window p) (ht : 0 < t) (ht' : t ≤ 1/2) :
    t*first p-t^2 ≤ (charFun (law p) t).im := by
  have := hp.prob
  have hi : Integrable (wave t) (law p) :=
    (integrable_const (1:ℝ)).mono' (by unfold wave; fun_prop) (ae_of_all _ fun x ↦ by simp)
  have he : charFun (law p) t = ∫ x, wave t x ∂law p := charFun_apply_real t
  have hx : Integrable (fun x ↦ x) (law p) := hp.at_first.2.2.1
  have hh : (∫ x, t*x - t^2 ∂law p) = t*first p - t^2 := by
    rw [integral_sub (hx.const_mul _) (integrable_const _),integral_const_mul,
      hp.at_first.2.2.2,integral_const,probReal_univ,one_smul]
  rw [← hh,he,show (∫ x, wave t x ∂law p).im = ∫ x, (wave t x).im ∂law p from
    (integral_im hi).symm]
  refine integral_mono_ae ((hx.const_mul _).sub (integrable_const _)) hi.im ?_
  filter_upwards [hp.support] with x hx'
  change t*x-t^2 ≤ (wave t x).im
  rw [wave,← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_im]
  have h0 := mul_pos ht hx'.1
  have h1 := mul_le_of_le_one_right ht.le hx'.2.le
  nlinarith [sin_ge_sub_cube h0.le,pow_le_pow_left₀ h0.le h1 3,
    mul_le_mul_of_nonneg_right ht' (sq_nonneg t)]

theorem imag_nonneg (hp : Window p) (ht : 0 < t) :
    0 ≤ (charFun (law (smooth p)) t).im := by
  have hi := congrArg Complex.im (hp.transform t)
  rw [Complex.im_ofReal_mul,Complex.I_mul_im,Complex.sub_re,Complex.one_re] at hi
  exact nonneg_of_mul_nonneg_right (hi.symm ▸ sub_nonneg.mpr
    ((Complex.re_le_norm _).trans (hp.hat_le t))) (mul_pos hp.first_pos ht)

theorem low_ratio {b u m q v : ℝ}
    (hb : 0 ≤ b) (hu : 0 ≤ u) (hm : m ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (1/4:ℝ) 1)
    (ht : 0 < t) (hv : 0 ≤ v) (hv' : t*m-t^2 ≤ v) :
    (b^2+(u+b*m*t)^2)*q ≤ (1+4*t^2)*(b^2 + u^2*q + 2*b*u*v) := by
  have hn := mul_nonneg hb hu
  have hz : t*m*q-v ≤ t^2 := by
    linarith [mul_le_of_le_one_right (mul_nonneg ht.le hm.1) hq.2]
  have hw : m^2*q ≤ 1 :=
    (mul_le_of_le_one_right (sq_nonneg m) hq.2).trans (pow_le_one₀ hm.1 hm.2)
  have hs : b^2 + u^2 ≤ 4*(b^2 + u^2*q + 2*b*u*v) - b^2 := by
    linarith [sq_nonneg b,mul_le_mul_of_nonneg_left hq.1 (sq_nonneg u),mul_nonneg hn hv]
  linarith only [mul_le_mul_of_nonneg_left hq.2 (sq_nonneg b),
    mul_le_mul_of_nonneg_left hz hn, mul_le_mul_of_nonneg_left hw
      (mul_nonneg (sq_nonneg b) (sq_nonneg t)),
    mul_le_mul_of_nonneg_left hs (sq_nonneg t),mul_nonneg (sq_nonneg (b-u)) (sq_nonneg t)]

theorem low_reference (hp : Window p) (hr : r ∈ Ioo (0:ℝ) 1) (ht : 0 < t) (ht' : t ≤ 1/2) :
    reference p r t * ‖charFun (law (smooth p)) t‖^2 ≤
      (1+4*t^2)*‖1-(r:ℂ)*hat p t‖^2 := by
  have hh := hp.smooth_window
  have := hh.prob
  have hc := (abs_norm_sub_norm_le (charFun (law (smooth p)) t) 1).trans
    (hh.at_first.chord t)
  rw [norm_one,abs_of_pos ht] at hc
  have hq : ‖charFun (law (smooth p)) t‖^2 ∈ Icc (1/4:ℝ) 1 := by
    constructor
    · nlinarith [(abs_le.mp hc).1,mul_le_of_le_one_right ht.le hh.first_le]
    · exact pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one t)
  rw [reference,width,add_mul _ _ t,radial_norm hp]
  exact low_ratio (sub_nonneg.mpr hr.2.le) (mul_pos (mul_pos hr.1 hp.first_pos) ht).le
    ⟨hh.first_pos.le,hh.first_le⟩ hq ht (imag_nonneg hp ht) (imag_lower hh ht ht')

theorem high_reference (hp : Window p) (hr : r ∈ Ioo (0:ℝ) 1) (hr' : 1/2 ≤ r)
    (ht : 1/2 < t) :
    reference p r t * ‖charFun (law (smooth p)) t‖^2 ≤
      (20 / (first p)^2)*‖1-(r:ℂ)*hat p t‖^2 := by
  have hb := sub_pos.mpr hr.2
  have hd := hp.first_pos
  have ht' : 0 < t := by linarith
  have hu : width p r ≤ 1 := by
    unfold width
    linarith [mul_le_of_le_one_right hr.1.le hp.first_le,
      mul_le_of_le_one_right hb.le hp.smooth_window.first_le]
  have hh : reference p r t ≤ 5*t^2 := by
    unfold reference
    have h₁ := pow_le_one₀ hb.le (sub_le_self 1 hr.1.le) (n := 2)
    rw [mul_pow]
    nlinarith [mul_le_of_le_one_left (sq_nonneg t) (pow_le_one₀ (width_pos hp hr).le hu (n := 2))]
  have hl : (first p)^2 * reference p r t ≤ 20 * (r*first p*t)^2 := by
    have hrq : 1/4 ≤ r^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (first p)),
      mul_le_mul_of_nonneg_right hrq (mul_nonneg (sq_nonneg (first p)) (sq_nonneg t))]
  rw [radial_norm hp,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have he := imag_nonneg hp ht'
  have := hr.1
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg ‖charFun (law (smooth p)) t‖),
    sq_nonneg (1-r),show 0 ≤ 2*(1-r)*(r*first p*t) * (charFun (law (smooth p)) t).im from
      by positivity]

end LogModulus

end MathPapers.OneSidedSmoothing
