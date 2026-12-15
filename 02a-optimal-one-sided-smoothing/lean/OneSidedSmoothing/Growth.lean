module

public import OneSidedSmoothing.Transverse

/-!
# Global quadratic growth and uniqueness of the auxiliary density
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

/-- A scalar lower bound for the Bregman defect of the complex modulus. -/
theorem transverse_defect_of_bound (z w : ℂ) {M : ℝ} (hw : ‖w‖ ≤ M) :
    transverse z (w-z)^2 ≤ (2*(1+M)) * (energy w - energy z - slope z (w-z)) := by
  let a := (1-w)*conj (phase z)
  have he : ‖a‖ = ‖1-w‖ := by
    unfold a
    rw [norm_mul, Complex.norm_conj, phase_norm, mul_one]
  have hh : energy w - energy z - slope z (w-z) = ‖a‖ - a.re := by
    rw [he]
    have hr := congrArg Complex.re (phase_norming z)
    simp only [slope, energy, a, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im, Complex.ofReal_re] at *
    linarith
  have ht : transverse z (w-z) = -a.im := by
    have hi := congrArg Complex.im (phase_norming z)
    simp only [transverse, a, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im, Complex.ofReal_im] at *
    linarith
  rw [ht, neg_sq, hh]
  have hn := norm_sub_le (1 : ℂ) w
  rw [norm_one] at hn
  have hr := Complex.re_le_norm a
  nlinarith [Complex.sq_norm_sub_sq_re a, mul_nonneg (sub_nonneg.mpr hr)
    (show 0 ≤ 2*(1+M)-(‖a‖+a.re) by linarith)]

variable {p q v : ℝ → ℝ}

theorem Tangent.left (hv : Tangent v) (x : ℝ) (hx : x ≤ 0) : v x = 0 :=
  hv.off x (fun hr ↦ hx.not_gt hr.1)

theorem Best.orthogonal (hp : Best p) (hv : Tangent v) :
    (∫ x, potential p x * v x) = 0 := by
  have he : (fun x ↦ potential p x * v x) =ᵐ[volume] fun x ↦ level p * v x := by
    filter_upwards [hp.contact] with x hx
    by_cases h : x ∈ Ioo (0 : ℝ) 1
    · rw [hx h]
    · simp [hv.off x h]
  rw [integral_congr_ae he, integral_const_mul, hv.zero, mul_zero]

theorem Best.bounded_growth (hp : Best p) (hq : Both q) (hv : Tangent (q-p))
    {M : ℝ} (hm : ∀ t, ‖hat q t‖ ≤ M) :
    squareMass (q-p) ≤ 2000000 * (1+M) * (action q - action p) := by
  have hs := hp.1.slope_integrable hv.toBoth
  have hd : Integrable (fun t ↦ energy (hat q t) - energy (hat p t)) :=
    hq.energy_integrable.sub hp.1.energy_integrable
  have hh := integral_mono (hp.1.transverse_integrable hv.toBoth)
    ((hd.sub hs).const_mul (2*(1+M))) (fun t ↦ by
      change transverse (hat p t) (hat (q-p) t) ^ 2 ≤ (2*(1+M)) * (energy (hat q t) -
        energy (hat p t) - slope (hat p t) (hat (q-p) t))
      rw [hat_sub hq.l1 hp.1.l1]
      exact transverse_defect_of_bound _ _ (hm t))
  have ho := hp.orthogonal hv
  simp only [Pi.sub_apply] at ho
  simp only [Pi.sub_apply, integral_const_mul, integral_sub hd hs,
    integral_sub hq.energy_integrable hp.1.energy_integrable, hp.1.pair hv.toBoth hv.left,
    ho, mul_zero, sub_zero] at hh
  unfold action
  linarith [hp.transverse_lower hv]

theorem Best.growth (hp : Best p) (hq : Window q) :
    squareMass (q-p) ≤ 4000000 * (action q - action p) := by
  simpa only [show (2000000:ℝ)*(1+1) = 4000000 by norm_num] using
    hp.bounded_growth hq.toBoth (hq.difference hp.1) hq.hat_le

theorem Best.unique (hp : Best p) (hq : Best q) : q =ᵐ[volume] p := by
  have hh := hp.growth hq.1
  have hz : squareMass (q-p) = 0 := by
    linarith [hq.2 _ hp.1, squareMass_nonneg (q-p)]
  have he := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg ((q-p) x))
    (hq.1.difference hp.1).l2.integrable_sq).mp hz
  exact he.mono fun _ hx ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

end MathPapers.OneSidedSmoothing
