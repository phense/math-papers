module

public import OneSidedSmoothing.ResponseForm

/-!
# Control of the whole tangent from the quadratic modulus response
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {p v : ℝ → ℝ} {C t : ℝ}

theorem sine_pointwise (hp : Best p) (hC : |t| * ‖hat p t‖ ≤ C) (ht : 0 < t) (v : ℝ → ℝ) :
    sineWeight v t ≤ 1120*form p v t + 8*C^2*‖hat v t‖^2 := by
  let z := transverse (hat p t) (hat v t)
  have he : |t*((hat v t).im-z)| ≤ 2*C*‖hat v t‖ := by
    rw [abs_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (rotate_error (hat p t) (hat v t)).2
      (abs_nonneg _)) ?_
    linarith only [mul_le_mul_of_nonneg_right hC (norm_nonneg (hat v t))]
  have hh := sq_le_sq.mpr (he.trans (le_abs_self _))
  have hl := mul_le_mul_of_nonneg_right (factor_bounds hp ht).1 (sq_nonneg z)
  unfold sineWeight form
  dsimp only [z] at *
  linarith only [hh,hl,sq_nonneg (t*((hat v t).im-2*z))]

theorem sine_integral (hp : Best p) (hv : Both v) (hi : IntegrableOn (form p v) (Ioi 0))
    (hC : ∀ t, |t| * ‖hat p t‖ ≤ C) :
    Integrable (sineWeight v) ∧ (∫ t, sineWeight v t) ≤
      2240*Q p v + 16*C^2*π*squareMass v := by
  have hh := hv.hat_two.norm.integrable_sq.integrableOn (s := Ioi 0)
  have hm := (hi.const_mul 1120).add (hh.const_mul (8*C^2))
  have hc := continuous_hat hv.l1
  have hj : IntegrableOn (sineWeight v) (Ioi 0) := by
    refine hm.mono' (by unfold sineWeight;apply Measurable.aestronglyMeasurable;fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (show 0 ≤ sineWeight v t by unfold sineWeight;positivity)]
    exact sine_pointwise hp (hC _) ht v
  have he (t : ℝ) : sineWeight v (-t) = sineWeight v t := by simp [sineWeight,hat_neg]
  have hk : Integrable (sineWeight v) := by
    have hu := hj.integrable_indicator measurableSet_Ioi
    refine (hu.add hu.comp_neg).congr ?_
    filter_upwards [ae_ne_zero] with t ht
    rcases ht.lt_or_gt with h|h
    · simp [Set.indicator,h,h.not_gt,he]
    · simp [Set.indicator,h,h.not_gt]
  refine ⟨hk,?_⟩
  have hb := setIntegral_mono_on hj hm measurableSet_Ioi (fun t ht ↦ sine_pointwise hp (hC t) ht v)
  rw [integral_even_half hk he,Q]
  rw [integral_add' (hi.const_mul _) (hh.const_mul _),integral_const_mul,
    integral_const_mul,hv.hat_half] at hb
  linarith only [hb]

theorem direction_of_finite (hp : Best p) (hv : Tangent v)
    (hi : IntegrableOn (form p v) (Ioi 0)) : Direction v := by
  obtain ⟨_,_,hC⟩ := Regularity.fourier_decay hp
  exact ⟨hv,(sine_derivative hv.toBoth (fun x hx ↦ hv.off x (fun h ↦ hx.not_gt h.1))
    (sine_integral hp hv.toBoth hi hC).1).1⟩

theorem transverse_pointwise (hp : Best p) (hv : Tangent v) (ht : 0 < t) :
    transverse (hat p t) (hat v t)^2 ≤ nearZero v t + 560000000*form p v t := by
  rcases le_or_gt t (1/1000) with h|h
  · have hh := (sq_le_sq.mpr ((transverse_bound (hat p t) (hat v t)).trans
      ((hv.chord t).trans (le_abs_self _))))
    rw [abs_of_pos ht,mul_pow] at hh
    rw [nearZero,indicator_of_mem (show t ∈ Ioc (0:ℝ) (1/1000) from ⟨ht,h⟩)]
    linarith only [hh,form_nonneg p v ht,hv.mass_le,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ht.le h 2) (sq_nonneg (∫ x, |v x|))]
  · rw [nearZero,indicator_of_notMem
      (show t ∉ Ioc (0:ℝ) (1/1000) from fun hx ↦ h.not_ge hx.2),zero_add,form]
    have hl : 1 ≤ 560000000 * factor p t := by
      nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/1000) h.le 2,
        (factor_bounds hp ht).1]
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) hl

theorem mass_coercive (hp : Best p) (hv : Direction v) :
    squareMass v ≤ 2000000000000000 * Q p v := by
  have ht := hp.1.transverse_integrable hv.toBoth
  have hh := hp.transverse_lower hv.toTangent
  rw [integral_even_half ht (fun t ↦ by
    rw [hat_neg,hat_neg,transverse_conj,neg_sq])] at hh
  have hi := hv.finite hp
  have hf := (nearZero_integral v).1.integrableOn (s := Ioi 0)
  have he := setIntegral_mono_on ht.integrableOn (hf.add (hi.const_mul 560000000))
    measurableSet_Ioi (fun _ hx ↦ transverse_pointwise hp hv.toTangent hx)
  rw [integral_add' hf (hi.const_mul _),integral_const_mul,nearZero_pos] at he
  unfold Q
  linarith only [hh,he,squareMass_nonneg v]

end Response

end MathPapers.OneSidedSmoothing
