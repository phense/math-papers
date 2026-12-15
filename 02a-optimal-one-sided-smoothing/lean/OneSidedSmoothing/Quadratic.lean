module

public import OneSidedSmoothing.SmoothDistance

/-!
# A complementary quadratic upper bound for densities on the contact interval
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

variable {p q : ℝ → ℝ} {ν : Measure ℝ}

theorem scalar_defect (z : ℂ) (r : ℝ) :
    2*r*(‖z‖-z.re) ≤ ‖z-(r : ℂ)‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_ofReal, Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  nlinarith [sq_nonneg (‖z‖ - r)]

theorem Window.modulus (hp : Window p) {t : ℝ} (ht : 0 < t) :
    ‖1-hat p t‖ = first p * t * ‖charFun (law (smooth p)) t‖ := by
  have hn := congrArg norm (hp.transform t)
  rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hp.first_pos ht),
    norm_mul,Complex.norm_I,one_mul] at hn
  exact hn.symm

theorem Window.defect_bound (hp : Window p) (ν : Measure ℝ) {t : ℝ} (ht : 0 < t) :
    2*‖1-hat p t‖ * defect p ν t ≤
      ‖charFun ν t - charFun (law (smooth p)) t‖^2 := by
  let r := ‖charFun (law (smooth p)) t‖
  have he : ‖paired p ν t - (r : ℂ)‖ = ‖charFun ν t - charFun (law (smooth p)) t‖ := by
    unfold r
    rw [paired, ← hp.norming ht, ← mul_sub, norm_mul]
    simp [phase_norm]
  have hh := scalar_defect (paired p ν t) r
  rw [he,norm_paired] at hh
  have hd : t * defect p ν t = ‖charFun ν t‖ - (paired p ν t).re := by
    rw [defect,mul_div_cancel₀ _ ht.ne']
  have hl : ‖1-hat p t‖ ≤ t * r := by
    rw [hp.modulus ht, mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg ht.le (norm_nonneg _)) hp.first_le
  rw [← hd] at hh
  linarith [mul_le_mul_of_nonneg_right hl (defect_nonneg p ν ht)]

theorem Best.defect_upper (hp : Best p) (hq : Window q) :
    (∫ t in Ioi 0, defect p (law q) t) ≤ 1200 * squareMass (q - smooth p) := by
  let v := q - smooth p
  have hv : Tangent v := hq.difference hp.1.smooth_window
  obtain ⟨u,hu⟩ := variation_exists hq.at_first hp.1.smooth_window.at_first hq.finite
    hp.1.smooth_window.finite
  have hd := (hu.dual hp.1 hq.finite).1
  have hb (t : ℝ) (ht : 0 < t) : 2*‖1-hat p t‖ * defect p (law q) t ≤ ‖hat v t‖^2 := by
    unfold v
    rw [hat_sub hq.l1 hp.1.smooth_window.l1, ← hq.char, ← hp.1.smooth_window.char]
    exact hp.1.defect_bound _ ht
  let f := (Ioc (0 : ℝ) 2).indicator (fun _ ↦ 420 * squareMass v)
  have hi : Integrable f :=
    (integrableOn_const (by rw [Real.volume_Ioc]; finiteness)).integrable_indicator measurableSet_Ioc
  have hh (t : ℝ) (ht : 0 < t) :
      defect p (law q) t ≤ f t + 70 * ‖hat v t‖^2 := by
    have hh := hb t ht
    have hn := defect_nonneg p (law q) ht
    rcases le_or_gt t 2 with h | h
    · have hsmall := hp.chord_small (t := t) (by rwa [abs_of_pos ht])
      rw [abs_of_pos ht] at hsmall
      have hl := pow_le_pow_left₀ (norm_nonneg _) (hv.chord t) 2
      rw [abs_of_pos ht,mul_pow] at hl
      rw [show f t = 420*squareMass v from indicator_of_mem
        (show t ∈ Ioc (0 : ℝ) 2 from ⟨ht,h⟩) _]
      apply le_of_mul_le_mul_left _ ht
      linarith [mul_le_mul_of_nonneg_right hsmall hn,
        mul_le_mul_of_nonneg_left hv.mass_le (sq_nonneg t),
        mul_le_mul_of_nonneg_right (show t^2 ≤ 2*t by nlinarith) (squareMass_nonneg v),
        mul_nonneg ht.le (sq_nonneg ‖hat v t‖)]
    · have hlarge := hp.chord_large (t := t) (by rw [abs_of_pos ht]; exact h.le)
      rw [show f t = 0 from indicator_of_notMem
        (show t ∉ Ioc (0 : ℝ) 2 from fun hx ↦ h.not_ge hx.2) _]
      linarith [mul_le_mul_of_nonneg_right hlarge hn]
  have hf : (∫ t in Ioi 0, f t) = 840*squareMass v := by
    rw [← integral_indicator measurableSet_Ioi, show (Ioi (0 : ℝ)).indicator f = f by
      ext t
      by_cases h : t ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h]
        exact (indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 2 from fun hx ↦ h hx.1) _).symm]
    unfold f
    rw [integral_indicator_const _ measurableSet_Ioc,Real.volume_real_Ioc,smul_eq_mul]
    norm_num
    ring
  have hj := hv.hat_two.norm.integrable_sq.integrableOn (s := Ioi 0)
  have h := integral_mono_ae hd (hi.integrableOn.add (hj.const_mul 70))
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ hh _ ht)
  simp only [Pi.add_apply, integral_add hi.integrableOn (hj.const_mul _),hf,
    integral_const_mul,hv.hat_half] at h
  change _ ≤ 1200 * squareMass v
  linarith [mul_le_mul_of_nonneg_right pi_lt_four.le (squareMass_nonneg v),squareMass_nonneg v]

theorem Best.interior_identity (hp : Best p) (hq : Window q) :
    J (law q) - J (law (smooth p)) + π * level p * (first q - first (smooth p)) =
      ∫ t in Ioi 0, defect p (law q) t := by
  obtain ⟨u,hu⟩ := variation_exists hq.at_first hp.1.smooth_window.at_first hq.finite
    hp.1.smooth_window.finite
  have he : (fun x ↦ potential p x * u x) =ᵐ[volume] (fun x ↦ level p * u x) := by
    filter_upwards [hp.contact,hu.rep] with x hx hx'
    rcases le_or_gt x 0 with h | h
    · simp [hu.left x h]
    rcases lt_or_ge x 1 with hy | hy
    · rw [hx ⟨h,hy⟩]
    · simp [hx',hq.surv_right hy,hp.1.smooth_window.surv_right hy]
  rw [(hu.dual hp.1 hq.finite).2, integral_congr_ae he, integral_const_mul,
    hu.integral hq.at_first hp.1.smooth_window.at_first]
  ring

/-- A quadratic error bound after normalizing any trial density on the
contact interval to mean one. -/
theorem Best.interior_upper (hp : Best p) (hq : Window q) :
    J (law q) + log (first q) - optimalValue p ≤ 1200 * squareMass (q - smooth p) := by
  refine le_trans ?_ (hp.defect_upper hq)
  rw [← hp.interior_identity hq,optimalValue]
  have hm := hp.1.smooth_window.first_pos
  have hl := Real.log_le_sub_one_of_pos (div_pos hq.first_pos hm)
  rw [log_div hq.first_pos.ne' hm.ne', div_eq_mul_inv,
    ← show π*level p = (first (smooth p))⁻¹ from
      eq_inv_of_mul_eq_one_left hp.level_identity] at hl
  linarith [hp.level_identity]

end MathPapers.OneSidedSmoothing
