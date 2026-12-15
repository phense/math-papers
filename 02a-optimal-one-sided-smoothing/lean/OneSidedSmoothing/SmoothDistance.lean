module

public import OneSidedSmoothing.Iteration

/-!
# Continuity of the survival density in L²
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

variable {p s : ℝ → ℝ}

theorem Window.survival_formula (hp : Window p) (x : ℝ) (hx : 0 < x) :
    surv (law p) x = ∫ y in Ioi x, p y := by
  rw [surv, indicator_of_mem (mem_Ioi.mpr hx), law,Measure.real,
    withDensity_apply _ measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal hp.l1.integrableOn (ae_of_all _ hp.nn),
    ENNReal.toReal_ofReal (integral_nonneg hp.nn)]

theorem Window.survival_difference (hs : Window s) (hp : Window p) (x : ℝ) :
    |surv (law s) x - surv (law p) x| ≤ ∫ y, |(s-p) y| := by
  rcases le_or_gt x 0 with hx | hx
  · rw [surv_nonpos _ hx,surv_nonpos _ hx,sub_self,abs_zero]
    exact integral_nonneg (fun _ ↦ abs_nonneg _)
  rw [hs.survival_formula x hx, hp.survival_formula x hx, ← integral_sub hs.l1.integrableOn
    hp.l1.integrableOn, ← integral_indicator measurableSet_Ioi]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (((hs.l1.sub hp.l1).indicator measurableSet_Ioi).abs)
      (hs.l1.sub hp.l1).abs (fun y ↦ ?_))
  by_cases hy : y ∈ Ioi x
  · rw [indicator_of_mem hy]; rfl
  · rw [indicator_of_notMem hy,abs_zero]; exact abs_nonneg _

theorem Window.first_difference (hs : Window s) (hp : Window p) :
    |first s - first p| ≤ ∫ x, |(s-p) x| := by
  rw [first,first,← integral_sub hs.moment_integrable hp.moment_integrable]
  refine abs_integral_le_integral_abs.trans (integral_mono
    (hs.moment_integrable.sub hp.moment_integrable).abs (hs.l1.sub hp.l1).abs (fun x ↦ ?_))
  change |x*s x - x*p x| ≤ |s x - p x|
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [← mul_sub, abs_mul, abs_of_pos hx.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hx.2.le
  · simp [hs.off x hx,hp.off x hx]

theorem Best.smooth_le (hp : Best p) (x : ℝ) : smooth p x ≤ 140 := by
  have := hp.1.prob
  rw [smooth,div_le_iff₀ hp.1.first_pos]
  linarith [hp.first_lower,surv_le_one (law p) x]

theorem Best.smooth_difference (hp : Best p) (hs : Window s) (hd : 1/128 ≤ first s) :
    squareMass (smooth s - smooth p) ≤ 5000000 * squareMass (s-p) := by
  let L := ∫ x, |(s-p) x|
  have hl : 0 ≤ L := integral_nonneg (fun _ ↦ abs_nonneg _)
  have he (x : ℝ) : (smooth s - smooth p) x ^ 2 ≤
      (32768*L^2) * (flat x + 140*smooth p x) := by
    by_cases h : x ∈ Ioo (0 : ℝ) 1
    · have h1 := hs.survival_difference hp.1 x
      have h2 := hs.first_difference hp.1
      have h3 := hp.1.smooth_window.nn x
      have h4 : first s * ((smooth s-smooth p) x) =
          surv (law s) x - surv (law p) x - (first s-first p)*smooth p x := by
        rw [Pi.sub_apply,mul_sub,sub_mul, smooth, smooth, mul_div_cancel₀ _ hs.first_pos.ne',
          mul_div_cancel₀ _ hp.1.first_pos.ne']
        ring
      have hb : |(smooth s - smooth p) x| ≤ 128*(L + L*smooth p x) := by
        have ha := abs_sub (surv (law s) x - surv (law p) x) ((first s-first p)*smooth p x)
        rw [← h4, abs_mul, abs_of_pos hs.first_pos, abs_mul, abs_of_nonneg h3] at ha
        change _ ≤ L at h1 h2
        linarith [mul_le_mul_of_nonneg_right hd (abs_nonneg ((smooth s - smooth p) x)),
          mul_le_mul_of_nonneg_right h2 h3]
      have hc : (1+smooth p x)^2 ≤ 2*(1+140*smooth p x) := by
        nlinarith [hp.smooth_le x, sq_nonneg (1-smooth p x),
          mul_le_mul_of_nonneg_right (hp.smooth_le x) h3]
      have hh := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs] at hh
      rw [flat,indicator_of_mem h]
      linarith [mul_le_mul_of_nonneg_left hc (sq_nonneg L)]
    · simp [hs.smooth_window.off x h,hp.1.smooth_window.off x h,flat_window.off x h]
  have hi : Integrable (fun x ↦ flat x + 140 * smooth p x) :=
    flat_window.l1.add (hp.1.smooth_window.l1.const_mul _)
  have hh := integral_mono (hs.smooth_window.difference hp.1.smooth_window).l2.integrable_sq
    (hi.const_mul _) he
  rw [integral_const_mul, integral_add flat_window.l1 (hp.1.smooth_window.l1.const_mul _),
    integral_const_mul, flat_window.mass,hp.1.smooth_window.mass] at hh
  change squareMass (smooth s - smooth p) ≤ _ at hh
  have hm : L^2 ≤ squareMass (s-p) := (hs.difference hp.1).mass_le
  linarith [squareMass_nonneg (s-p)]

end MathPapers.OneSidedSmoothing
