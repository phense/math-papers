module

public import OneSidedSmoothing.Exterior

/-!
# Controlling a truncated variation by the primal deficit
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

variable {p u v r : ℝ → ℝ} {ν : Measure ℝ}

theorem Variation.transverse_high [IsProbabilityMeasure ν]
    (hu : Variation ν (law (smooth p)) u) (hp : Window p)
    {t : ℝ} (ht : 1/1000 ≤ t) :
    transverse (hat p t) (hat u t) ^ 2 ≤ 2000 * defect p ν t := by
  have ht' : 0 < t := by linarith
  let z := paired p ν t
  have he : z.im = t * transverse (hat p t) (hat u t) := by
    unfold z
    rw [hu.paired_eq hp ht', Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
    rfl
  have hz : ‖z‖ ≤ 1 := (norm_paired _ _ _).trans_le (norm_charFun_le_one t)
  have hh : z.im ^ 2 ≤ 2*(‖z‖ - z.re) := by
    have hr := Complex.re_le_norm z
    nlinarith [Complex.sq_norm_sub_sq_re z,
      mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 2-(‖z‖ + z.re) by linarith)]
  rw [he, mul_pow] at hh
  have hd : ‖z‖ - z.re = t * defect p ν t := by
    unfold z
    rw [norm_paired,defect,mul_div_cancel₀ _ ht'.ne']
  rw [hd] at hh
  apply le_of_mul_le_mul_left _ ht'
  linarith [mul_le_mul_of_nonneg_right (show t ≤ 1000*t^2 by
    nlinarith [mul_le_mul_of_nonneg_left ht ht'.le]) (sq_nonneg
      (transverse (hat p t) (hat u t)))]

theorem transverse_sub (z w y : ℂ) :
    transverse z (w-y)^2 ≤ 2 * transverse z w^2 + 2 * ‖y‖^2 := by
  have he : transverse z (w-y) = transverse z w - transverse z y := by
    rw [transverse, mul_sub, Complex.sub_im]
    rfl
  rw [he]
  nlinarith [sq_nonneg (transverse z w + transverse z y),
    sq_le_sq.mpr ((transverse_bound z y).trans (le_abs_self _))]

def nearZero (v : ℝ → ℝ) :=
  (Ioc (0 : ℝ) (1/1000)).indicator (fun _ ↦ squareMass v/1000000)

theorem nearZero_integral (v : ℝ → ℝ) :
    Integrable (nearZero v) ∧ (∫ t, nearZero v t) = squareMass v / 1000000000 := by
  unfold nearZero
  refine ⟨(integrableOn_const (by rw [Real.volume_Ioc]; finiteness)).integrable_indicator
    measurableSet_Ioc, ?_⟩
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul]
  norm_num
  ring

theorem Variation.truncated_estimate [IsProbabilityMeasure ν]
    (hu : Variation ν (law (smooth p)) u) (hp : Window p)
    (hr : Both r) (hv : Tangent v) (he : v = u-r) {t : ℝ} (ht : 0 < t) :
    transverse (hat p t) (hat v t)^2 ≤
      nearZero v t + 4000 * defect p ν t + 2 * ‖hat r t‖^2 := by
  have hd := defect_nonneg p ν ht
  rcases le_or_gt t (1/1000) with h | h
  · rw [nearZero,indicator_of_mem (show t ∈ Ioc (0 : ℝ) (1/1000) from ⟨ht,h⟩)]
    have hh := (transverse_bound (hat p t) (hat v t)).trans (hv.chord t)
    rw [abs_of_pos ht] at hh
    have hl := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs, mul_pow] at hl
    have hc := mul_le_mul_of_nonneg_left hv.mass_le (sq_nonneg t)
    have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le h 2) (squareMass_nonneg v)
    linarith [sq_nonneg ‖hat r t‖]
  · have hh := hu.transverse_high hp h.le
    rw [nearZero, indicator_of_notMem
      (show t ∉ Ioc (0 : ℝ) (1/1000) from fun hx ↦ h.not_ge hx.2), he, hat_sub hu.l1 hr.l1]
    linarith [transverse_sub (hat p t) (hat u t) (hat r t)]

theorem nearZero_pos (v : ℝ → ℝ) :
    (∫ t in Ioi 0, nearZero v t) = squareMass v/1000000000 := by
  rw [← integral_indicator measurableSet_Ioi, ← (nearZero_integral v).2]
  congr 1
  funext t
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem ht]
  · rw [indicator_of_notMem ht, nearZero, indicator_of_notMem
      (show t ∉ Ioc (0 : ℝ) (1/1000) from fun h ↦ ht h.1)]

theorem Both.hat_half (hr : Both r) :
    (∫ t in Ioi 0, ‖hat r t‖^2) = π * squareMass r := by
  have hh := integral_even_half hr.hat_two.norm.integrable_sq fun t ↦ by simp [hat_neg]
  rw [hr.plancherel] at hh
  unfold squareMass
  linarith

theorem Best.truncated_upper (h : Best p) (hu : Variation ν (law (smooth p)) u)
    (hn : LawAt ν (first (smooth p))) (fn : FiniteCost ν)
    (hr : Both r) (hv : Tangent v) (he : v = u-r) :
    squareMass v ≤ 10000000 * (1000 * (J ν - J (law (smooth p))) + 2 * squareMass r) := by
  have := hn.1
  have hi := h.1.transverse_integrable hv.toBoth
  have hd := (hu.dual h.1 fn).1
  have hj := (nearZero_integral v).1.integrableOn (s := Ioi 0)
  have hk := hr.hat_two.norm.integrable_sq.integrableOn (s := Ioi 0)
  have hs : IntegrableOn (fun t ↦ nearZero v t + 4000 * defect p ν t) (Ioi 0) :=
    hj.add (hd.const_mul _)
  have hb := integral_mono_ae (hi.integrableOn (s := Ioi 0)) (hs.add (hk.const_mul 2))
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
      hu.truncated_estimate h.1 hr hv he ht)
  simp only [Pi.add_apply, integral_add hs (hk.const_mul _), integral_add hj (hd.const_mul _),
    integral_const_mul, nearZero_pos, hr.hat_half] at hb
  have hl := h.transverse_lower hv
  rw [integral_even_half hi (fun t ↦ by simp [hat_neg,transverse_conj])] at hl
  have hc := mul_le_mul_of_nonneg_right pi_lt_four.le (squareMass_nonneg r)
  linarith [h.gap hu hn fn, sub_nonneg.mpr (h.optimal hn fn), squareMass_nonneg r]

end MathPapers.OneSidedSmoothing
