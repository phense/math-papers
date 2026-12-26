module

public import PaperLib.NumberTheory.ClassFieldHecke.Linnik.ContourBounds
import Mathlib.Tactic

/-! A short-interval prime estimate with a shifted fourfold convolution.
The argument keeps explicit dependence on the exceptional zero. -/

public section
noncomputable section
namespace MersennePrimes.ShortIntervalLinnik

open Complex Filter MeasureTheory Real Set Finset
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators Topology

/-! ### Section 1: Shifted Narrow 4-Fold Box-Spline Kernel `narrowWeight` -/

/-- Shifted 4-fold normalized box-spline kernel supported on `[1 - h, 1]`. -/
def narrowWeight (h : ℝ) (u : ℝ) : ℝ :=
  unitBoxSpline (h / 4) 4 (u - (1 - h))

private lemma bilatLaplace_unitBoxSpline_one_eq_setInt (δ : ℝ) (z : ℂ) :
    bilatLaplace (unitBoxSpline δ 1) z =
      (δ⁻¹ : ℂ) * ∫ s in Set.Ioc 0 δ, Complex.exp (-z * (s : ℂ)) := by
  have hfun : (fun u : ℝ ↦ (unitBoxSpline δ 1 u : ℂ) * Complex.exp (-z * (u : ℂ))) =
      (Set.Icc 0 δ).indicator (fun u ↦ (δ⁻¹ : ℂ) * Complex.exp (-z * (u : ℂ))) := funext fun u ↦ by
    by_cases hu : u ∈ Set.Icc 0 δ <;> simp [unitBoxSpline_one_def, hu]
  rw [bilatLaplace_def, hfun, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    MeasureTheory.integral_const_mul]

private lemma bilatLaplace_unitBoxSpline_one_aux {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    bilatLaplace (unitBoxSpline δ 1) z =
      if z = 0 then 1 else (1 - Complex.exp (-z * (δ : ℂ))) / (z * (δ : ℂ)) := by
  rw [bilatLaplace_unitBoxSpline_one_eq_setInt, ← intervalIntegral.integral_of_le hδ.le]
  split_ifs with hz
  · subst hz; simp [hδ.ne']
  · have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) δ,
        HasDerivAt (fun x : ℝ ↦ -(Complex.exp (-z * (x : ℂ)) / z))
          (Complex.exp (-z * (u : ℂ))) u := fun u _ ↦ by
      have he : HasDerivAt (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)))
          ((-z) * Complex.exp (-z * (u : ℂ))) u := by
        simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt).const_mul (-z)).cexp
      exact ((he.div_const z).fun_neg).congr_deriv (by field_simp [hz])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-z * (x : ℂ))).intervalIntegrable 0 δ)]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    field_simp [hz, hδc]; ring

private lemma bilatLaplace_boxConvStep_aux {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ}
    (hmeas : Measurable g) (hint : Integrable g) (R : ℝ)
    (hsupp : ∀ u, u ∉ Set.Icc 0 R → g u = 0) (z : ℂ) :
    bilatLaplace (boxConvStep δ g) z =
      bilatLaplace g z * bilatLaplace (unitBoxSpline δ 1) z := by
  let h : ℝ → ℂ := fun v ↦ (g v : ℂ) * Complex.exp (-z * (v : ℂ))
  have hh_int : Integrable h := by
    refine Integrable.mono' (hint.norm.const_mul (Real.exp (|z.re| * max R 0)))
      ((Complex.continuous_ofReal.measurable.comp hmeas).mul
        (by fun_prop : Measurable fun v : ℝ ↦ Complex.exp (-z * (v : ℂ)))).aestronglyMeasurable
      (Eventually.of_forall fun v ↦ ?_)
    by_cases hv : v ∈ Set.Icc 0 R
    · rw [norm_mul, Complex.norm_real, Complex.norm_exp, mul_comm]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg (g v))
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      nlinarith [hv.1, hv.2.trans (le_max_left R 0), neg_le_abs z.re, abs_nonneg z.re]
    · simp [h, hsupp v hv]
  have hstep : (fun u : ℝ ↦ (boxConvStep δ g u : ℂ) * Complex.exp (-z * (u : ℂ))) =
      fun u ↦ (δ⁻¹ : ℂ) * ∫ s in Set.Ioc 0 δ, h (u - s) * Complex.exp (-z * (s : ℂ)) :=
    funext fun u ↦ by
      rw [boxConvStep_def, show ∫ t in (u - δ)..u, g t = ∫ s in (0 : ℝ)..δ, g (u - s) by
          simp [intervalIntegral.integral_comp_sub_left],
        intervalIntegral.integral_of_le hδ.le, Complex.ofReal_mul, Complex.ofReal_inv,
        ← integral_complex_ofReal, mul_assoc, ← MeasureTheory.integral_mul_const]
      congr 1; refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only [h]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 δ)
  have hprod_meas : AEStronglyMeasurable
      (Function.uncurry fun u s : ℝ ↦ h (u - s) * Complex.exp (-z * (s : ℂ)))
      (volume.prod ν) := by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ g (p.1 - p.2)) :=
      hmeas.comp (measurable_fst.sub measurable_snd)
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ Complex.exp (-z * ((p.1 - p.2 : ℝ) : ℂ))) := by
      fun_prop
    exact (((Complex.continuous_ofReal.measurable.comp hm1).mul hm2).mul
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ Complex.exp (-z * (p.2 : ℂ)))).aestronglyMeasurable
  have hprod_int : Integrable
      (Function.uncurry fun u s : ℝ ↦ h (u - s) * Complex.exp (-z * (s : ℂ))) (volume.prod ν) := by
    rw [MeasureTheory.integrable_prod_iff' hprod_meas]
    refine ⟨Eventually.of_forall fun s ↦ by
      simpa [Function.uncurry] using (hh_int.comp_sub_right s).mul_const _, ?_⟩
    simp only [Function.uncurry]
    have hnorm : (fun s : ℝ ↦ ∫ u : ℝ, ‖h (u - s) * Complex.exp (-z * (s : ℂ))‖) =
        fun s : ℝ ↦ (∫ u : ℝ, ‖h u‖) * ‖Complex.exp (-z * (s : ℂ))‖ := funext fun s ↦ by
      simp_rw [norm_mul]
      rw [MeasureTheory.integral_mul_const,
        MeasureTheory.integral_sub_right_eq_self (fun u ↦ ‖h u‖) s]
    rw [hnorm]
    exact ((by fun_prop : Continuous fun s : ℝ ↦ (∫ u : ℝ, ‖h u‖) *
      ‖Complex.exp (-z * (s : ℂ))‖).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [bilatLaplace_def, hstep, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_integral_swap hprod_int]
  have hinner : (fun s : ℝ ↦ ∫ u : ℝ, h (u - s) * Complex.exp (-z * (s : ℂ))) =
      fun s : ℝ ↦ bilatLaplace g z * Complex.exp (-z * (s : ℂ)) := funext fun s ↦ by
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_sub_right_eq_self h s,
      bilatLaplace_def]
  rw [hinner, MeasureTheory.integral_const_mul, bilatLaplace_unitBoxSpline_one_eq_setInt]; ring

private lemma unitBoxSpline_props_aux {δ : ℝ} (hδ : 0 < δ) :
    ∀ {k : ℕ}, 1 ≤ k →
      Measurable (unitBoxSpline δ k) ∧ Integrable (unitBoxSpline δ k) ∧
      (∀ z : ℂ, bilatLaplace (unitBoxSpline δ k) z = (bilatLaplace (unitBoxSpline δ 1) z) ^ k)
  | 0, hk => by omega
  | 1, _ => by
    rw [show unitBoxSpline δ 1 = (Set.Icc 0 δ).indicator (fun _ ↦ δ⁻¹) from
      funext (unitBoxSpline_one_def δ)]
    refine ⟨measurable_const.indicator measurableSet_Icc, ?_, fun z ↦ (pow_one _).symm⟩
    exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  | k + 2, _ => by
    obtain ⟨hmeas, hint, hlap⟩ := unitBoxSpline_props_aux hδ (k := k + 1) (by omega)
    have hstep : unitBoxSpline δ (k + 2) = boxConvStep δ (unitBoxSpline δ (k + 1)) :=
      funext (unitBoxSpline_add_two_def δ k)
    have hcont : Continuous (unitBoxSpline δ (k + 2)) :=
      continuous_unitBoxSpline hδ (by omega)
    have hcomp : HasCompactSupport (unitBoxSpline δ (k + 2)) :=
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := (0 : ℝ)) (b := ((k + 2 : ℕ) : ℝ) * δ)) fun u hu ↦ by
          by_contra hnot; exact hu (unitBoxSpline_eq_zero_of_notMem hδ (by omega) hnot)
    refine ⟨hcont.measurable, hcont.integrable_of_hasCompactSupport hcomp, fun z ↦ ?_⟩
    rw [hstep, bilatLaplace_boxConvStep_aux hδ hmeas hint (((k + 1 : ℕ) : ℝ) * δ)
      (fun u hu ↦ unitBoxSpline_eq_zero_of_notMem hδ (by omega) hu) z, hlap z, ← pow_succ]

private lemma narrowWeight_nonneg {h : ℝ} (hh : 0 < h) (u : ℝ) : 0 ≤ narrowWeight h u :=
  unitBoxSpline_nonneg (by positivity) 4 (u - (1 - h))

private lemma narrowWeight_eq_zero_of_notMem {h : ℝ} (hh : 0 < h) {u : ℝ}
    (hu : u ∉ Set.Icc (1 - h) 1) : narrowWeight h u = 0 := by
  refine unitBoxSpline_eq_zero_of_notMem (by positivity) (by decide) fun hmem ↦ hu ?_
  have h4 : ((4 : ℕ) : ℝ) * (h / 4) = h := by push_cast; ring
  rw [h4] at hmem
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

private lemma narrowWeight_le {h : ℝ} (hh : 0 < h) (u : ℝ) : narrowWeight h u ≤ 4 / h := by
  have h1 := unitBoxSpline_le_inv (by positivity : 0 < h / 4) (by decide : 1 ≤ 4) (u - (1 - h))
  simpa [narrowWeight, inv_div] using h1

private lemma continuous_narrowWeight {h : ℝ} (hh : 0 < h) : Continuous (narrowWeight h) :=
  (continuous_unitBoxSpline (by positivity) (by decide)).comp (continuous_id.sub continuous_const)

private lemma integrable_narrowWeight {h : ℝ} (hh : 0 < h) : Integrable (narrowWeight h) :=
  ((unitBoxSpline_props_aux (by positivity : 0 < h / 4) (by decide : 1 ≤ 4)).2.1).comp_sub_right
    (1 - h)

private lemma bilatLaplace_narrowWeight_shift {h : ℝ} (z : ℂ) :
    bilatLaplace (narrowWeight h) z =
      Complex.exp (-z * ((1 - h : ℝ) : ℂ)) * bilatLaplace (unitBoxSpline (h / 4) 4) z := by
  rw [bilatLaplace_def, bilatLaplace_def]
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun u : ℝ ↦ (unitBoxSpline (h / 4) 4 (u - (1 - h)) : ℂ) *
      Complex.exp (-z * (u : ℂ))) (1 - h)
  rw [show ∫ u : ℝ, (narrowWeight h u : ℂ) * Complex.exp (-z * (u : ℂ)) =
      ∫ v : ℝ, (unitBoxSpline (h / 4) 4 v : ℂ) *
        Complex.exp (-z * ((v + (1 - h) : ℝ) : ℂ)) by
    simp only [narrowWeight]
    rw [← hshift]; congr 1; funext v; simp only [add_sub_cancel_right],
    ← MeasureTheory.integral_const_mul]
  congr 1; funext v
  rw [← mul_assoc, mul_comm (Complex.exp (-z * ((1 - h : ℝ) : ℂ))), mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma bilatLaplace_narrowWeight_zero {h : ℝ} (hh : 0 < h) :
    bilatLaplace (narrowWeight h) 0 = 1 := by
  rw [bilatLaplace_narrowWeight_shift,
    (unitBoxSpline_props_aux (by positivity : 0 < h / 4) (by decide : 1 ≤ 4)).2.2 0,
    bilatLaplace_unitBoxSpline_one_aux (by positivity : 0 < h / 4) 0]
  simp

private lemma integral_narrowWeight {h : ℝ} (hh : 0 < h) : ∫ u : ℝ, narrowWeight h u = 1 :=
  Complex.ofReal_injective <| by
    have h0 := bilatLaplace_narrowWeight_zero hh
    rwa [bilatLaplace_zero, integral_complex_ofReal] at h0

private lemma bilatLaplace_narrowWeight_eq {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ≠ 0) :
    bilatLaplace (narrowWeight h) z =
      Complex.exp (-z) * ((Complex.exp (z * ((h / 4 : ℝ) : ℂ)) - 1) / (z * ((h / 4 : ℝ) : ℂ))) ^ 4 := by
  rw [bilatLaplace_narrowWeight_shift,
    (unitBoxSpline_props_aux (by positivity : 0 < h / 4) (by decide : 1 ≤ 4)).2.2 z,
    bilatLaplace_unitBoxSpline_one_aux (by positivity : 0 < h / 4) z]
  simp only [hz, ↓reduceIte]
  set a : ℂ := ((h / 4 : ℝ) : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hexp : Complex.exp (-z * ((1 - h : ℝ) : ℂ)) =
      Complex.exp (-z) * (Complex.exp (z * a)) ^ 4 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; dsimp only [a]; push_cast; ring
  rw [hexp, mul_assoc, ← mul_pow]
  congr 2
  have h1 : Complex.exp (z * a) * Complex.exp (-z * a) = 1 := by
    rw [← Complex.exp_add, show z * a + -z * a = 0 by ring, Complex.exp_zero]
  rw [mul_div_assoc', mul_sub, mul_one, h1]

private lemma bilatLaplace_narrowWeight_neg_mul_log {h x : ℝ} (hh : 0 < h) (hx : 1 < x)
    {s : ℂ} (hs : s ≠ 0) :
    let r : ℝ := h * Real.log x / 4
    bilatLaplace (narrowWeight h) (-s * (Real.log x : ℂ)) =
      (x : ℂ) ^ s * ((1 - Complex.exp (-s * (r : ℂ))) / (s * (r : ℂ))) ^ 4 := by
  intro r
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hz : -s * (Real.log x : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hs) (Complex.ofReal_ne_zero.mpr hlogx.ne')
  rw [bilatLaplace_narrowWeight_eq hh hz]
  have hxcpow : Complex.exp (-(-s * (Real.log x : ℂ))) = (x : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne'),
      ← Complex.ofReal_log (zero_lt_one.trans hx).le]
    congr 1; ring
  have harg : -s * (Real.log x : ℂ) * ((h / 4 : ℝ) : ℂ) = -s * (r : ℂ) := by
    dsimp only [r]; push_cast; ring
  rw [hxcpow, harg]
  congr 2
  rw [neg_mul, div_neg, ← neg_div, neg_sub]

private lemma norm_bilatLaplace_narrowWeight_le_exp {h : ℝ} (hh : 0 < h) (z : ℂ) {M : ℝ}
    (hM : ∀ u ∈ Set.Icc (1 - h) 1, -z.re * u ≤ M) :
    ‖bilatLaplace (narrowWeight h) z‖ ≤ Real.exp M := by
  rw [bilatLaplace_def]
  calc ‖∫ u : ℝ, (narrowWeight h u : ℂ) * Complex.exp (-z * (u : ℂ))‖
      ≤ ∫ u : ℝ, narrowWeight h u * Real.exp M :=
        MeasureTheory.norm_integral_le_of_norm_le ((integrable_narrowWeight hh).mul_const _)
          (Eventually.of_forall fun u ↦ by
            by_cases hu : u ∈ Set.Icc (1 - h) 1
            · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (narrowWeight_nonneg hh u),
                Complex.norm_exp]
              exact mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by simpa [neg_mul, Complex.mul_re] using hM u hu))
                (narrowWeight_nonneg hh u)
            · simp [narrowWeight_eq_zero_of_notMem hh hu])
    _ = Real.exp M := by rw [MeasureTheory.integral_mul_const, integral_narrowWeight hh, one_mul]

private lemma isAdmissibleContourWeight_narrowWeight {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 2) :
    IsAdmissibleContourWeight (narrowWeight h) := by
  let C : ℝ := 4 * Real.exp 2 * (8 * Real.exp 2 / h) ^ 4
  rw [isAdmissibleContourWeight_iff]
  refine ⟨continuous_narrowWeight hh, fun u hu ↦ narrowWeight_eq_zero_of_notMem hh
    fun hmem ↦ hu ⟨by linarith [hmem.1], hmem.2⟩, C, by positivity, fun s hs ↦ ?_⟩
  have hre := abs_le.mp hs
  by_cases hnorm : 1 ≤ ‖s‖
  · have hs0 : s ≠ 0 := fun h0 ↦ by subst h0; norm_num at hnorm
    have h1 : ‖bilatLaplace (narrowWeight h) s‖ ≤
        Real.exp 2 * (8 * Real.exp 2 / h) ^ 4 / ‖s‖ ^ 4 := by
      rw [bilatLaplace_narrowWeight_eq hh hs0, norm_mul, norm_pow, norm_div, Complex.norm_exp]
      have hre1 : (-s).re ≤ 2 := by rw [Complex.neg_re]; linarith [hre.1]
      have hre2 : (s * ((h / 4 : ℝ) : ℂ)).re ≤ 2 := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        nlinarith [hre.2]
      have hnum : ‖Complex.exp (s * ((h / 4 : ℝ) : ℂ)) - 1‖ ≤ 2 * Real.exp 2 := by
        calc ‖Complex.exp (s * ((h / 4 : ℝ) : ℂ)) - 1‖
            ≤ ‖Complex.exp (s * ((h / 4 : ℝ) : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = Real.exp (s * ((h / 4 : ℝ) : ℂ)).re + 1 := by rw [Complex.norm_exp, norm_one]
          _ ≤ Real.exp 2 + Real.exp 2 := by
              linarith [Real.exp_le_exp.mpr hre2, Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)]
          _ = 2 * Real.exp 2 := by ring
      have hden : ‖s * ((h / 4 : ℝ) : ℂ)‖ = ‖s‖ * (h / 4) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hdiv : ‖Complex.exp (s * ((h / 4 : ℝ) : ℂ)) - 1‖ / ‖s * ((h / 4 : ℝ) : ℂ)‖ ≤
          (8 * Real.exp 2 / h) / ‖s‖ := by
        rw [hden]
        have hpos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
        rw [div_le_div_iff₀ (by positivity) hpos]
        calc ‖Complex.exp (s * ((h / 4 : ℝ) : ℂ)) - 1‖ * ‖s‖
            ≤ 2 * Real.exp 2 * ‖s‖ := mul_le_mul_of_nonneg_right hnum hpos.le
          _ = (8 * Real.exp 2 / h) * (‖s‖ * (h / 4)) := by field_simp [hh.ne']; ring
      have hpow : (‖Complex.exp (s * ((h / 4 : ℝ) : ℂ)) - 1‖ / ‖s * ((h / 4 : ℝ) : ℂ)‖) ^ 4 ≤
          (8 * Real.exp 2 / h) ^ 4 / ‖s‖ ^ 4 :=
        (pow_le_pow_left₀ (by positivity) hdiv 4).trans_eq (div_pow _ _ 4)
      calc Real.exp (-s).re * (‖Complex.exp (s * ((h / 4 : ℝ) : ℂ)) - 1‖ / ‖s * ((h / 4 : ℝ) : ℂ)‖) ^ 4
          ≤ Real.exp 2 * ((8 * Real.exp 2 / h) ^ 4 / ‖s‖ ^ 4) :=
            mul_le_mul (Real.exp_le_exp.mpr hre1) hpow (by positivity) (by positivity)
        _ = Real.exp 2 * (8 * Real.exp 2 / h) ^ 4 / ‖s‖ ^ 4 := by ring
    have hsq : (1 + ‖s‖) ^ 2 ≤ 4 * ‖s‖ ^ 4 := by
      have : ‖s‖ ^ 2 ≤ ‖s‖ ^ 4 := pow_le_pow_right₀ hnorm (by decide)
      nlinarith
    calc ‖bilatLaplace (narrowWeight h) s‖
        ≤ Real.exp 2 * (8 * Real.exp 2 / h) ^ 4 / ‖s‖ ^ 4 := h1
      _ ≤ C / (1 + ‖s‖) ^ 2 := by
          dsimp only [C]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hpos : 0 < Real.exp 2 * (8 * Real.exp 2 / h) ^ 4 := by positivity
          nlinarith
  · push Not at hnorm
    have hint : ‖bilatLaplace (narrowWeight h) s‖ ≤ Real.exp 2 :=
      norm_bilatLaplace_narrowWeight_le_exp hh s fun u hu ↦ by nlinarith [hu.1, hu.2, hre.1]
    have hCge : 4 * Real.exp 2 ≤ C := by
      dsimp only [C]
      have h1 : (1 : ℝ) ≤ 8 * Real.exp 2 / h := by
        rw [one_le_div hh]; linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)]
      have hpow : (1 : ℝ) ≤ (8 * Real.exp 2 / h) ^ 4 := one_le_pow₀ h1
      nlinarith [Real.exp_pos 2]
    calc ‖bilatLaplace (narrowWeight h) s‖ ≤ (4 * Real.exp 2) / 4 := by linarith
      _ ≤ C / 4 := div_le_div_of_nonneg_right hCge (by norm_num)
      _ ≤ C / (1 + ‖s‖) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [norm_nonneg s])

private lemma bilatLaplace_narrowWeight_ofReal_re (h r : ℝ) :
    (bilatLaplace (narrowWeight h) (r : ℂ)).re = ∫ u : ℝ, narrowWeight h u * Real.exp (-r * u) := by
  have hfun : (fun u : ℝ ↦ (narrowWeight h u : ℂ) * Complex.exp (-(r : ℂ) * (u : ℂ))) =
      fun u : ℝ ↦ ((narrowWeight h u * Real.exp (-r * u) : ℝ) : ℂ) := funext fun u ↦ by
    rw [Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; push_cast; ring
  rw [bilatLaplace_def, hfun, integral_complex_ofReal, Complex.ofReal_re]

private lemma bilatLaplace_narrowWeight_neg_real_im {h : ℝ} (σ x : ℝ) :
    (bilatLaplace (narrowWeight h) (-(σ : ℂ) * (Real.log x : ℂ))).im = 0 := by
  have hfun : (fun u : ℝ ↦ (narrowWeight h u : ℂ) *
      Complex.exp (-(-(σ : ℂ) * (Real.log x : ℂ)) * (u : ℂ))) =
      fun u : ℝ ↦ ((narrowWeight h u * Real.exp (σ * Real.log x * u) : ℝ) : ℂ) := funext fun u ↦ by
    rw [Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; push_cast; ring
  rw [bilatLaplace_def, hfun, integral_complex_ofReal, Complex.ofReal_im]

private lemma exp_quarter_le_two : Real.exp (1 / 4 : ℝ) ≤ 2 := by
  by_contra! hgt
  have hsq : (4 : ℝ) < (Real.exp (1 / 4 : ℝ)) ^ 2 := by nlinarith
  have h4 : (16 : ℝ) < ((Real.exp (1 / 4 : ℝ)) ^ 2) ^ 2 := by nlinarith
  have hpow : ((Real.exp (1 / 4 : ℝ)) ^ 2) ^ 2 = Real.exp 1 := by
    rw [← pow_mul, ← Real.exp_nat_mul]; norm_num
  linarith [Real.exp_one_lt_d9]

/-- Main-term lower bound for `h = 1 / (2 * Δ * log x)` (`Δ ≥ 2`): `X / 2 ≤ F(1).re ≤ X`. -/
private lemma bilatLaplace_narrowWeight_one_bounds {x Δ : ℝ} (hx : 1 < x) (hΔ : 2 ≤ Δ) :
    let h : ℝ := 1 / (2 * Δ * Real.log x)
    x / 2 ≤ (bilatLaplace (narrowWeight h) (-(Real.log x : ℂ))).re ∧
      (bilatLaplace (narrowWeight h) (-(Real.log x : ℂ))).re ≤ x := by
  intro h
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hh : 0 < h := by dsimp only [h]; positivity
  have hre : (bilatLaplace (narrowWeight h) (-(Real.log x : ℂ))).re =
      ∫ u : ℝ, narrowWeight h u * Real.exp (Real.log x * u) := by
    simpa [neg_neg] using bilatLaplace_narrowWeight_ofReal_re h (-Real.log x)
  have hint : Integrable (fun u : ℝ ↦ narrowWeight h u * Real.exp (Real.log x * u)) :=
    ((continuous_narrowWeight hh).mul (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 1 - h) (b := 1))
        fun u hu ↦ by by_contra hnot; exact hu (by simp [narrowWeight_eq_zero_of_notMem hh hnot]))
  have hxpos : 0 < x := zero_lt_one.trans hx
  rw [hre]
  constructor
  · have he_ge : x / 2 ≤ Real.exp (Real.log x * (1 - h)) := by
      have harg : Real.log x * (1 - h) = Real.log x - 1 / (2 * Δ) := by
        dsimp only [h]; field_simp [hlogx.ne']
      rw [harg, Real.exp_sub, Real.exp_log hxpos]
      have hle2 : Real.exp (1 / (2 * Δ)) ≤ 2 := by
        have h14 : 1 / (2 * Δ) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        exact (Real.exp_le_exp.mpr h14).trans exp_quarter_le_two
      exact div_le_div_of_nonneg_left hxpos.le (Real.exp_pos _) hle2
    calc x / 2 = ∫ u : ℝ, narrowWeight h u * (x / 2) := by
          rw [MeasureTheory.integral_mul_const, integral_narrowWeight hh, one_mul]
      _ ≤ ∫ u : ℝ, narrowWeight h u * Real.exp (Real.log x * u) :=
          MeasureTheory.integral_mono ((integrable_narrowWeight hh).mul_const _) hint fun u ↦ by
            by_cases hu : u ∈ Set.Icc (1 - h) 1
            · exact mul_le_mul_of_nonneg_left
                (he_ge.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.1 hlogx.le)))
                (narrowWeight_nonneg hh u)
            · simp [narrowWeight_eq_zero_of_notMem hh hu]
  · calc ∫ u : ℝ, narrowWeight h u * Real.exp (Real.log x * u)
        ≤ ∫ u : ℝ, narrowWeight h u * x :=
          MeasureTheory.integral_mono hint ((integrable_narrowWeight hh).mul_const _) fun u ↦ by
            by_cases hu : u ∈ Set.Icc (1 - h) 1
            · exact mul_le_mul_of_nonneg_left
                ((Real.exp_le_exp.mpr (show Real.log x * u ≤ Real.log x by nlinarith [hu.2])).trans_eq
                  (Real.exp_log hxpos))
                (narrowWeight_nonneg hh u)
            · simp [narrowWeight_eq_zero_of_notMem hh hu]
      _ = x := by rw [MeasureTheory.integral_mul_const, integral_narrowWeight hh, one_mul]

/-- Siegel-zero difference lower bound for `narrowWeight h` (`0 < h ≤ 1/2`):
`(1/4) * min 1 ((1 - β₁) * log x) * F(1).re ≤ F(1).re - c * F(β₁).re` for any `c ≤ 1`. -/
private lemma bilatLaplace_narrowWeight_sub_siegel_ge {h x β₁ c : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1 / 2) (hx : 1 < x) (hβ₁1 : β₁ < 1) (hc : c ≤ 1) :
    (1 / 4 : ℝ) * min 1 ((1 - β₁) * Real.log x) *
        (bilatLaplace (narrowWeight h) (-(Real.log x : ℂ))).re ≤
      (bilatLaplace (narrowWeight h) (-(Real.log x : ℂ))).re -
        c * (bilatLaplace (narrowWeight h) (-(β₁ : ℂ) * (Real.log x : ℂ))).re := by
  have hLpos : 0 < Real.log x := Real.log_pos hx
  have hint_exp (r : ℝ) : Integrable (fun u : ℝ ↦ narrowWeight h u * Real.exp (r * u)) :=
    ((continuous_narrowWeight hh).mul (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 1 - h) (b := 1))
        fun u hu ↦ by by_contra hnot; exact hu (by simp [narrowWeight_eq_zero_of_notMem hh hnot]))
  have hF1 : (bilatLaplace (narrowWeight h) (-(Real.log x : ℂ))).re =
      ∫ u : ℝ, narrowWeight h u * Real.exp (Real.log x * u) := by
    simpa [neg_neg] using bilatLaplace_narrowWeight_ofReal_re h (-Real.log x)
  have hFβ : (bilatLaplace (narrowWeight h) (-(β₁ : ℂ) * (Real.log x : ℂ))).re =
      ∫ u : ℝ, narrowWeight h u * Real.exp (β₁ * Real.log x * u) := by
    rw [show -(β₁ : ℂ) * (Real.log x : ℂ) = ((-(β₁ * Real.log x) : ℝ) : ℂ) by push_cast; ring]
    simpa [neg_neg] using bilatLaplace_narrowWeight_ofReal_re h (-(β₁ * Real.log x))
  have hFβ_nn : 0 ≤ (bilatLaplace (narrowWeight h) (-(β₁ : ℂ) * (Real.log x : ℂ))).re := by
    rw [hFβ]
    exact MeasureTheory.integral_nonneg fun u ↦
      mul_nonneg (narrowWeight_nonneg hh u) (Real.exp_nonneg _)
  suffices h1 : (1 / 4 : ℝ) * min 1 ((1 - β₁) * Real.log x) *
      (bilatLaplace (narrowWeight h) (-(Real.log x : ℂ))).re ≤
      (bilatLaplace (narrowWeight h) (-(Real.log x : ℂ))).re -
        (bilatLaplace (narrowWeight h) (-(β₁ : ℂ) * (Real.log x : ℂ))).re by
    nlinarith [mul_le_mul_of_nonneg_right hc hFβ_nn]
  have hq (a : ℝ) (ha : 0 ≤ a) : (1 / 4 : ℝ) * min 1 a ≤ 1 - Real.exp (-(a / 2)) := by
    by_cases ha1 : a ≤ 1
    · rw [min_eq_right ha1]
      have hprod : (1 : ℝ) ≤ (1 - a / 4) * Real.exp (a / 2) :=
        (by nlinarith : (1 : ℝ) ≤ (1 - a / 4) * (1 + a / 2)).trans
          (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (a / 2)]) (by linarith))
      have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg (-(a / 2)))
      rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
      linarith
    · push Not at ha1; rw [min_eq_left ha1.le, mul_one]
      have hneg : Real.exp (-(a / 2)) ≤ 2 / 3 :=
        (Real.exp_le_exp.mpr (by linarith : -(a / 2) ≤ -(1 / 2 : ℝ))).trans <| by
          rw [Real.exp_neg]
          exact (inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2)
            (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)])).trans_eq (by norm_num)
      linarith
  rw [hF1, hFβ, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_sub (hint_exp (Real.log x)) (hint_exp (β₁ * Real.log x))]
  refine MeasureTheory.integral_mono ((hint_exp (Real.log x)).const_mul _)
    ((hint_exp (Real.log x)).sub (hint_exp (β₁ * Real.log x))) fun u ↦ ?_
  by_cases hu : u ∈ Set.Icc (1 - h) 1
  · set a : ℝ := (1 - β₁) * Real.log x
    have ha : 0 ≤ a := mul_nonneg (by linarith) hLpos.le
    have hexp : Real.exp (Real.log x * u) * Real.exp (-(a * u)) =
        Real.exp (β₁ * Real.log x * u) := by rw [← Real.exp_add]; congr 1; dsimp only [a]; ring
    rw [show narrowWeight h u * Real.exp (Real.log x * u) -
        narrowWeight h u * Real.exp (β₁ * Real.log x * u) =
        (1 - Real.exp (-(a * u))) * (narrowWeight h u * Real.exp (Real.log x * u)) by
      linarith [show narrowWeight h u * (Real.exp (Real.log x * u) * Real.exp (-(a * u))) =
        narrowWeight h u * Real.exp (β₁ * Real.log x * u) from congrArg _ hexp]]
    exact mul_le_mul_of_nonneg_right ((hq a ha).trans
      (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith [hu.1, ha])) 1))
      (mul_nonneg (narrowWeight_nonneg hh u) (Real.exp_nonneg _))
  · simp [narrowWeight_eq_zero_of_notMem hh hu]

private lemma norm_bilatLaplace_narrowWeight_le_rpow {h x : ℝ} (hh : 0 < h) (hx : 1 < x)
    {s : ℂ} (hs : 0 ≤ s.re) :
    ‖bilatLaplace (narrowWeight h) (-s * (Real.log x : ℂ))‖ ≤ x ^ s.re := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hx)]
  refine norm_bilatLaplace_narrowWeight_le_exp hh (-s * (Real.log x : ℂ)) fun u hu ↦ ?_
  have hprod : 0 ≤ s.re * Real.log x := mul_nonneg hs (Real.log_pos hx).le
  simp only [neg_mul, Complex.neg_re, neg_neg, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  nlinarith [hu.2]

private lemma norm_bilatLaplace_narrowWeight_decay {x Δ : ℝ} (hx : 1 < x) (hΔ : 2 ≤ Δ)
    {s : ℂ} (hs_re : 0 ≤ s.re) (hs0 : s ≠ 0) :
    let h : ℝ := 1 / (2 * Δ * Real.log x)
    ‖bilatLaplace (narrowWeight h) (-s * (Real.log x : ℂ))‖ ≤
      x ^ s.re * (16 * Δ / ‖s‖) ^ 4 := by
  intro h
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hh : 0 < h := by dsimp only [h]; positivity
  have hxpos : 0 < x := zero_lt_one.trans hx
  rw [bilatLaplace_narrowWeight_neg_mul_log hh hx hs0, norm_mul, norm_pow, norm_div,
    Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
  set r : ℝ := h * Real.log x / 4
  have hr : r = 1 / (8 * Δ) := by dsimp only [r, h]; field_simp [hlogx.ne']; ring
  have hr_pos : 0 < r := by rw [hr]; positivity
  have hnum : ‖1 - Complex.exp (-s * (r : ℂ))‖ ≤ 2 := by
    calc ‖1 - Complex.exp (-s * (r : ℂ))‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-s * (r : ℂ))‖ := norm_sub_le _ _
      _ = 1 + Real.exp (-s.re * r) := by
          rw [norm_one, Complex.norm_exp]
          simp [neg_mul, Complex.mul_re]
      _ ≤ 1 + 1 := by
          have : -s.re * r ≤ 0 := by nlinarith
          linarith [Real.exp_le_one_iff.mpr this]
      _ = 2 := by norm_num
  have hden : ‖s * (r : ℂ)‖ = ‖s‖ * r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hsnorm : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hdiv : ‖1 - Complex.exp (-s * (r : ℂ))‖ / ‖s * (r : ℂ)‖ ≤ 16 * Δ / ‖s‖ := by
    rw [hden, div_le_div_iff₀ (by positivity) hsnorm]
    have hmul := mul_le_mul_of_nonneg_right hnum hsnorm.le
    have hr_eq : 16 * Δ * (‖s‖ * r) = 2 * ‖s‖ := by
      rw [hr]; field_simp [show Δ ≠ 0 by linarith]; ring
    linarith
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv 4)
    (Real.rpow_nonneg hxpos.le _)

private lemma norm_bilatLaplace_narrowWeight_neg_half {x Δ : ℝ} (hx : 1 < x) (hΔ : 2 ≤ Δ) (t : ℝ) :
    let h : ℝ := 1 / (2 * Δ * Real.log x)
    ‖bilatLaplace (narrowWeight h) (-(-1 / 2 + (t : ℂ) * Complex.I) * (Real.log x : ℂ))‖ ≤
      x ^ (-(1 / 2 : ℝ)) * (96 * Δ) ^ 4 * (1 + |t|) ^ (-4 : ℝ) := by
  intro h
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hh : 0 < h := by dsimp only [h]; positivity
  have hxpos : 0 < x := zero_lt_one.trans hx
  set s : ℂ := -1 / 2 + (t : ℂ) * Complex.I
  have hsre : s.re = -(1 / 2 : ℝ) := by norm_num [s]
  have hs0 : s ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; rw [hsre, Complex.zero_re] at this; norm_num at this
  rw [bilatLaplace_narrowWeight_neg_mul_log hh hx hs0, norm_mul, norm_pow, norm_div,
    Complex.norm_cpow_eq_rpow_re_of_pos hxpos, hsre]
  set r : ℝ := h * Real.log x / 4
  have hr : r = 1 / (8 * Δ) := by dsimp only [r, h]; field_simp [hlogx.ne']; ring
  have hr_pos : 0 < r := by rw [hr]; positivity
  have hnum : ‖1 - Complex.exp (-s * (r : ℂ))‖ ≤ 3 := by
    have hre_arg : (-s * (r : ℂ)).re = r / 2 := by
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, hsre]; ring
    have hexp_le2 : Real.exp (r / 2) ≤ 2 := by
      have hr2 : r / 2 ≤ 1 / 4 := by
        rw [hr, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact (Real.exp_le_exp.mpr hr2).trans exp_quarter_le_two
    calc ‖1 - Complex.exp (-s * (r : ℂ))‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-s * (r : ℂ))‖ := norm_sub_le _ _
      _ = 1 + Real.exp (r / 2) := by rw [norm_one, Complex.norm_exp, hre_arg]
      _ ≤ 3 := by linarith
  have hs_ge : (1 + |t|) / 4 ≤ ‖s‖ := by
    have h1 : (1 / 2 : ℝ) ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s; rw [hsre] at this; norm_num at this; exact this
    have h2 : |t| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
    linarith
  have hsnorm : 0 < ‖s‖ := lt_of_lt_of_le (by positivity) hs_ge
  have hdiv : ‖1 - Complex.exp (-s * (r : ℂ))‖ / ‖s * (r : ℂ)‖ ≤ (96 * Δ) / (1 + |t|) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 3 * (1 + |t|) ≤ 96 * Δ * (‖s‖ * r) := by
      have : 96 * Δ * (‖s‖ * r) = 12 * ‖s‖ := by
        rw [hr]; field_simp [show Δ ≠ 0 by linarith]; ring
      rw [this]; linarith
    exact (mul_le_mul_of_nonneg_right hnum (by positivity)).trans h1
  have hpow : (‖1 - Complex.exp (-s * (r : ℂ))‖ / ‖s * (r : ℂ)‖) ^ 4 ≤
      (96 * Δ) ^ 4 * (1 + |t|) ^ (-4 : ℝ) := by
    calc (‖1 - Complex.exp (-s * (r : ℂ))‖ / ‖s * (r : ℂ)‖) ^ 4
        ≤ ((96 * Δ) / (1 + |t|)) ^ 4 := pow_le_pow_left₀ (by positivity) hdiv 4
      _ = (96 * Δ) ^ 4 * ((1 + |t|) ^ 4)⁻¹ := by rw [div_pow, div_eq_mul_inv]
      _ = (96 * Δ) ^ 4 * (1 + |t|) ^ (-4 : ℝ) := by
          rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
            Real.rpow_natCast]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hxpos.le _)

/-! ### Section 2: Explicit-Formula Bounds (LHS Prime Count, Origin, Left Vertical Line) -/

private lemma card_higher_primePow_le_aux {x : ℝ} (hx : 4 ≤ x)
    [DecidablePred fun n : ℕ ↦ ∃ q m : ℕ, q.Prime ∧ 2 ≤ m ∧ q ^ m = n] :
    ((Finset.filter (fun n : ℕ ↦ ∃ q m : ℕ, q.Prime ∧ 2 ≤ m ∧ q ^ m = n)
        (Finset.Icc 1 ⌊x⌋₊)).card : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) * Real.log x := by
  set N := ⌊x⌋₊
  set S := Finset.filter (fun n : ℕ ↦ ∃ q m : ℕ, q.Prime ∧ 2 ≤ m ∧ q ^ m = n) (Finset.Icc 1 N)
  set B : Finset (ℕ × ℕ) := Finset.Icc 2 (Nat.sqrt N) ×ˢ Finset.Icc 2 (Nat.log 2 N)
  have hsub : S ⊆ B.image (fun p : ℕ × ℕ ↦ p.1 ^ p.2) := by
    intro n hn; simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨_, hnN⟩, q, m, hqp, hm2, rfl⟩ := hn
    exact Finset.mem_image.mpr ⟨(q, m), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hqp.two_le, Nat.le_sqrt.mpr <|
        (sq q).symm.trans_le ((Nat.pow_le_pow_right hqp.pos hm2).trans hnN)⟩,
      Finset.mem_Icc.mpr ⟨hm2, Nat.le_log_of_pow_le (by decide)
        ((Nat.pow_le_pow_left hqp.two_le m).trans hnN)⟩⟩, rfl⟩
  have hcard_nat : S.card ≤ Nat.sqrt N * Nat.log 2 N :=
    (Finset.card_le_card hsub).trans <| Finset.card_image_le.trans <|
      (Finset.card_product _ _).trans_le <| by
        simp only [Nat.card_Icc]; exact Nat.mul_le_mul (by omega) (by omega)
  have hx_pos : 0 < x := by linarith
  have hN_pos : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hsqrt_le : (Nat.sqrt N : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le <| by
      calc ((Nat.sqrt N : ℝ)) ^ 2 = ((Nat.sqrt N * Nat.sqrt N : ℕ) : ℝ) := by push_cast; ring
        _ ≤ x := (Nat.cast_le.mpr (Nat.sqrt_le N)).trans (Nat.floor_le hx_pos.le)
  have hlog2_le : (Nat.log 2 N : ℝ) ≤ 2 * Real.log x := by
    have hlog := Real.log_le_log (by positivity) <|
      (show (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)).trans (Nat.floor_le hx_pos.le)
    rw [Real.log_pow] at hlog
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  calc (S.card : ℝ) ≤ (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) := by exact_mod_cast hcard_nat
    _ ≤ x ^ (1 / 2 : ℝ) * (2 * Real.log x) :=
        mul_le_mul hsqrt_le hlog2_le (Nat.cast_nonneg _) (by positivity)
    _ = 2 * x ^ (1 / 2 : ℝ) * Real.log x := by ring

/-- Upper bound on the real part of the narrow-kernel LHS in terms of the number of primes
`q ∈ (X - X / Δ, X]` with `q ≡ a [MOD d]`, plus the higher prime-power error. -/
private lemma narrow_lhs_re_le_primeCount_add {d a : ℕ} (hd : d ≠ 0) (hcop : Nat.Coprime a d)
    {x Δ : ℝ} (hx4 : 4 ≤ x) (hΔ : 2 ≤ Δ) (hxd : (d : ℝ) < x - x / Δ) :
    let h : ℝ := 1 / (2 * Δ * Real.log x)
    let P := (Finset.Icc 1 ⌊x⌋₊).filter fun q : ℕ ↦
      x - x / Δ < (q : ℝ) ∧ (q : ℝ) ≤ x ∧ q.Prime ∧ q ≡ a [MOD d]
    (∑ χ : RayClassCharacter (ratModulus d hd),
      (((χ ((ratModulusEquivZMod d hd).symm (ZMod.unitOfCoprime a hcop)))⁻¹ : ℂˣ) : ℂ) *
        ((Real.log x : ℂ)⁻¹ * ∑ᶠ n : ℕ, rayClassLogDerivCoeff χ n *
          (narrowWeight h (Real.log (n : ℝ) / Real.log x) : ℂ))).re ≤
      (P.card : ℝ) * (8 * (d : ℝ) * Δ * Real.log x) +
        16 * (d : ℝ) * Δ * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by
  classical
  intro h P
  set 𝔪 := ratModulus d hd
  set c_a : RayClassGroup 𝔪 := (ratModulusEquivZMod d hd).symm (ZMod.unitOfCoprime a hcop)
  have hx1 : 1 < x := by linarith
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hh : 0 < h := by dsimp only [h]; positivity
  have hh_le_half : h ≤ 1 / 2 := by
    have hlog4 : (1 : ℝ) ≤ Real.log x := by
      have he4 : Real.exp 1 ≤ x := le_trans (by linarith [Real.exp_one_lt_d9]) hx4
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he4
    dsimp only [h]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set N := ⌊x⌋₊
  have hfin_eq (χ : RayClassCharacter 𝔪) :
      (∑ᶠ n : ℕ, rayClassLogDerivCoeff χ n *
          (narrowWeight h (Real.log (n : ℝ) / Real.log x) : ℂ)) =
        ∑ n ∈ Finset.Icc 1 N, rayClassLogDerivCoeff χ n *
          (narrowWeight h (Real.log (n : ℝ) / Real.log x) : ℂ) := by
    refine finsum_eq_sum_of_support_subset _ fun n hn ↦ ?_
    rw [Function.mem_support] at hn; rw [Finset.mem_coe, Finset.mem_Icc]
    have hn0 : n ≠ 0 := fun h0 ↦ by subst h0; simp [rayClassLogDerivCoeff_def] at hn
    have hmem : Real.log (n : ℝ) / Real.log x ∈ Set.Icc (1 - h) 1 := by
      by_contra hnot; exact hn (by simp [narrowWeight_eq_zero_of_notMem hh hnot])
    refine ⟨by omega, Nat.le_floor ?_⟩
    rw [← Real.exp_log (Nat.cast_pos.mpr (by omega)), ← Real.exp_log hxpos]
    exact Real.exp_le_exp.mpr (by simpa using (div_le_iff₀ hlogx).mp hmem.2)
  have hswap :
      (∑ χ : RayClassCharacter 𝔪, (((χ c_a)⁻¹ : ℂˣ) : ℂ) *
          ((Real.log x : ℂ)⁻¹ * ∑ᶠ n : ℕ, rayClassLogDerivCoeff χ n *
            (narrowWeight h (Real.log (n : ℝ) / Real.log x) : ℂ))) =
        (Real.log x : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          (∑ χ : RayClassCharacter 𝔪, (((χ c_a)⁻¹ : ℂˣ) : ℂ) * rayClassLogDerivCoeff χ n) *
            (narrowWeight h (Real.log (n : ℝ) / Real.log x) : ℂ) := by
    simp_rw [hfin_eq, ← mul_assoc, mul_comm (((_ : ℂˣ) : ℂ)) ((Real.log x : ℂ)⁻¹), mul_assoc,
      ← Finset.mul_sum]
    congr 1; simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ ↦ (Finset.sum_mul _ _ _).symm
  set S_pp := Finset.filter (fun n : ℕ ↦ ∃ q m : ℕ, q.Prime ∧ 2 ≤ m ∧ q ^ m = n) (Finset.Icc 1 N)
  have hmem_gt_low : ∀ n ∈ Finset.Icc 1 N,
      Real.log (n : ℝ) / Real.log x ∈ Set.Icc (1 - h) 1 → x - x / Δ < (n : ℝ) := by
    intro n hn hmem
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hlogn : Real.log x - 1 / (2 * Δ) ≤ Real.log (n : ℝ) := by
      have h1 := (le_div_iff₀ hlogx).mp hmem.1
      have h2 : (1 - h) * Real.log x = Real.log x - 1 / (2 * Δ) := by
        dsimp only [h]; field_simp [hlogx.ne']
      linarith
    have hexp_n : x * Real.exp (-(1 / (2 * Δ))) ≤ (n : ℝ) := by
      rw [← Real.exp_log hn_pos, ← Real.exp_log hxpos, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hlin : 1 - 1 / Δ < Real.exp (-(1 / (2 * Δ))) := by
      have h1 := Real.add_one_le_exp (-(1 / (2 * Δ)))
      have h2 : 1 / (2 * Δ) < 1 / Δ := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    have hmul := mul_lt_mul_of_pos_left hlin hxpos
    rw [mul_sub, mul_one, mul_one_div] at hmul
    exact hmul.trans_le hexp_n
  have hsum_sub :
      ∑ n ∈ Finset.Icc 1 N,
        (∑ χ : RayClassCharacter 𝔪, (((χ c_a)⁻¹ : ℂˣ) : ℂ) * rayClassLogDerivCoeff χ n) *
          (narrowWeight h (Real.log (n : ℝ) / Real.log x) : ℂ) =
      ∑ n ∈ P ∪ S_pp,
        (∑ χ : RayClassCharacter 𝔪, (((χ c_a)⁻¹ : ℂˣ) : ℂ) * rayClassLogDerivCoeff χ n) *
          (narrowWeight h (Real.log (n : ℝ) / Real.log x) : ℂ) := by
    refine (Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)) fun n hn hnPS ↦ ?_).symm
    by_cases hmem : Real.log (n : ℝ) / Real.log x ∈ Set.Icc (1 - h) 1
    · by_cases hnp : n.Prime
      · have hgt : x - x / Δ < (n : ℝ) := hmem_gt_low n hn hmem
        have hdn : d < n := Nat.cast_lt.mp (hxd.trans hgt)
        rw [sum_inv_mul_rayClassLogDerivCoeff_rat_prime hd hcop hnp hdn]
        by_cases hmod : n ≡ a [MOD d]
        · exfalso; apply hnPS; apply Finset.mem_union_left
          exact Finset.mem_filter.mpr ⟨hn, hgt,
            (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hxpos.le), hnp, hmod⟩
        · simp [hmod]
      · have hall0 (χ : RayClassCharacter 𝔪) : rayClassLogDerivCoeff χ n = 0 := by
          by_contra hnz
          apply hnPS; apply Finset.mem_union_right
          exact Finset.mem_filter.mpr ⟨hn,
            (norm_rayClassLogDerivCoeff_rat_le_and_primePow hd χ).2 hnp hnz⟩
        simp [hall0]
    · simp [narrowWeight_eq_zero_of_notMem hh hmem]
  have hterm_norm (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      ‖(∑ χ : RayClassCharacter 𝔪, (((χ c_a)⁻¹ : ℂˣ) : ℂ) * rayClassLogDerivCoeff χ n) *
          (narrowWeight h (Real.log (n : ℝ) / Real.log x) : ℂ)‖ ≤
        (d : ℝ) * Real.log x * (8 * Δ * Real.log x) := by
    have hlogn_le : Real.log (n : ℝ) ≤ Real.log x :=
      Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1)
        ((Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hxpos.le))
    have hsum_le :
        ‖∑ χ : RayClassCharacter 𝔪, (((χ c_a)⁻¹ : ℂˣ) : ℂ) * rayClassLogDerivCoeff χ n‖ ≤
          (d : ℝ) * Real.log x := by
      calc ‖∑ χ : RayClassCharacter 𝔪, (((χ c_a)⁻¹ : ℂˣ) : ℂ) * rayClassLogDerivCoeff χ n‖
          ≤ ∑ χ : RayClassCharacter 𝔪, ‖(((χ c_a)⁻¹ : ℂˣ) : ℂ) * rayClassLogDerivCoeff χ n‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _χ : RayClassCharacter 𝔪, Real.log x := Finset.sum_le_sum fun χ _ ↦ by
            rw [norm_mul, norm_character_inv_apply, one_mul]
            exact (norm_rayClassLogDerivCoeff_rat_le_and_primePow hd χ).1.trans hlogn_le
        _ ≤ (d : ℝ) * Real.log x := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              card_rayClassCharacter_ratModulus hd]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le d)) hlogx.le
    have hw_le : narrowWeight h (Real.log (n : ℝ) / Real.log x) ≤ 8 * Δ * Real.log x := by
      have h1 := narrowWeight_le hh (Real.log (n : ℝ) / Real.log x)
      have h2 : 4 / h = 8 * Δ * Real.log x := by dsimp only [h]; field_simp [hlogx.ne']; ring
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (narrowWeight_nonneg hh _)]
    exact mul_le_mul hsum_le hw_le (narrowWeight_nonneg hh _) (by positivity)
  have hcard_union : ((P ∪ S_pp).card : ℝ) ≤ (P.card : ℝ) + (S_pp.card : ℝ) := by
    exact_mod_cast Finset.card_union_le P S_pp
  have hsub_union : P ∪ S_pp ⊆ Finset.Icc 1 N :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hswap, hsum_sub]
  calc ((Real.log x : ℂ)⁻¹ * ∑ n ∈ P ∪ S_pp, _).re
      ≤ ‖(Real.log x : ℂ)⁻¹ * ∑ n ∈ P ∪ S_pp, _‖ := Complex.re_le_norm _
    _ ≤ (Real.log x)⁻¹ * (((P ∪ S_pp).card : ℝ) * ((d : ℝ) * Real.log x * (8 * Δ * Real.log x))) := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hlogx.le]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <|
          (Finset.sum_le_sum fun n hn ↦ hterm_norm n (hsub_union hn)).trans_eq (by simp))
          (inv_nonneg.mpr hlogx.le)
    _ = ((P ∪ S_pp).card : ℝ) * (8 * (d : ℝ) * Δ * Real.log x) := by field_simp [hlogx.ne']
    _ ≤ ((P.card : ℝ) + (S_pp.card : ℝ)) * (8 * (d : ℝ) * Δ * Real.log x) :=
        mul_le_mul_of_nonneg_right hcard_union (by positivity)
    _ ≤ ((P.card : ℝ) + 2 * x ^ (1 / 2 : ℝ) * Real.log x) * (8 * (d : ℝ) * Δ * Real.log x) :=
        mul_le_mul_of_nonneg_right
          (add_le_add le_rfl (by convert card_higher_primePow_le_aux hx4)) (by positivity)
    _ = (P.card : ℝ) * (8 * (d : ℝ) * Δ * Real.log x) +
          16 * (d : ℝ) * Δ * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by ring

private lemma narrow_origin_sum_norm_le {d : ℕ} (hd : d ≠ 0) {h : ℝ} (hh : 0 < h)
    (hord0 : ∀ χ : RayClassCharacter (ratModulus d hd),
      analyticOrderNatAt (rayClassHeckeL χ) 0 ≤ Module.finrank ℚ ℚ)
    (c_a : RayClassGroup (ratModulus d hd)) :
    ‖∑ χ : RayClassCharacter (ratModulus d hd),
        (((χ c_a)⁻¹ : ℂˣ) : ℂ) *
          ((analyticOrderNatAt (rayClassHeckeL χ) 0 : ℂ) *
            bilatLaplace (narrowWeight h) 0)‖ ≤ (d : ℝ) := by
  calc ‖∑ χ : RayClassCharacter (ratModulus d hd), _‖
      ≤ ∑ χ : RayClassCharacter (ratModulus d hd),
          ‖(((χ c_a)⁻¹ : ℂˣ) : ℂ) *
            ((analyticOrderNatAt (rayClassHeckeL χ) 0 : ℂ) *
              bilatLaplace (narrowWeight h) 0)‖ := norm_sum_le _ _
    _ ≤ ∑ _χ : RayClassCharacter (ratModulus d hd), (1 : ℝ) := Finset.sum_le_sum fun χ _ ↦ by
        rw [bilatLaplace_narrowWeight_zero hh, mul_one, norm_mul, norm_character_inv_apply,
          one_mul, Complex.norm_natCast]
        exact_mod_cast (by simpa using hord0 χ : analyticOrderNatAt (rayClassHeckeL χ) 0 ≤ 1)
    _ ≤ (d : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          card_rayClassCharacter_ratModulus hd]
        exact Nat.cast_le.mpr (Nat.totient_le d)

private lemma narrow_left_vertical_sum_norm_le {d : ℕ} (hd : d ≠ 0) (hd2 : 2 ≤ d)
    {C_LO x Δ : ℝ} (hCLO : 0 < C_LO) (hx : 1 < x) (hΔ : 2 ≤ Δ)
    (hld : ∀ (χ : RayClassCharacter (ratModulus d hd)) (t : ℝ),
      ‖-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
          rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))‖ ≤
        C_LO * (Real.log ((NumberField.discr ℚ).natAbs * Ideal.absNorm
            (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) +
          (Module.finrank ℚ ℚ : ℝ) * Real.log (|t| + 3)))
    (c_a : RayClassGroup (ratModulus d hd)) :
    let h : ℝ := 1 / (2 * Δ * Real.log x)
    ‖∑ χ : RayClassCharacter (ratModulus d hd),
        (((χ c_a)⁻¹ : ℂˣ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t : ℝ, (-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
              rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))) *
            bilatLaplace (narrowWeight h)
              (-(-1 / 2 + (t : ℂ) * Complex.I) * (Real.log x : ℂ)))‖ ≤
      3 * C_LO * (d : ℝ) * Real.log (d : ℝ) * (96 * Δ) ^ 4 * x ^ (-(1 / 2 : ℝ)) := by
  intro h
  have hlogd_ge : (1 / 2 : ℝ) ≤ Real.log (d : ℝ) := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) (Nat.ofNat_le_cast.mpr hd2)]
  set K_int : ℝ := 5 * C_LO * Real.log (d : ℝ) * (96 * Δ) ^ 4 * x ^ (-(1 / 2 : ℝ))
  have hsingle (χ : RayClassCharacter (ratModulus d hd)) :
      ‖∫ t : ℝ, (-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
          rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))) *
        bilatLaplace (narrowWeight h)
          (-(-1 / 2 + (t : ℂ) * Complex.I) * (Real.log x : ℂ))‖ ≤ K_int * Real.pi := by
    refine (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul K_int)
      (Eventually.of_forall fun t ↦ ?_)).trans_eq
        (by rw [integral_const_mul, integral_univ_inv_one_add_sq])
    rw [norm_mul]
    have h1 := hld χ t
    rw [NumberField.discr_rat, Int.natAbs_one, Nat.cast_one, one_mul,
      Module.finrank_self, Nat.cast_one, one_mul] at h1
    have hcond_le : Real.log (Ideal.absNorm
        (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) ≤ Real.log (d : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr <| Nat.pos_of_ne_zero <|
        mt Ideal.absNorm_eq_zero_iff.mp
          (PrimitiveRayClassCharacter.of χ).conductor.finitePart_ne_zero)
        (Nat.cast_le.mpr (absNorm_conductor_of_le_ratModulus hd χ))
    have hld' : ‖-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
        rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))‖ ≤
        5 * C_LO * Real.log (d : ℝ) * (1 + |t|) := by
      have hlogt : Real.log (|t| + 3) ≤ 2 * (1 + |t|) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < |t| + 3), abs_nonneg t]
      have h5 : Real.log (d : ℝ) + 2 * (1 + |t|) ≤ 5 * Real.log (d : ℝ) * (1 + |t|) := by
        nlinarith [abs_nonneg t, hlogd_ge]
      calc _ ≤ C_LO * (Real.log (d : ℝ) + 2 * (1 + |t|)) :=
            h1.trans (mul_le_mul_of_nonneg_left (add_le_add hcond_le hlogt) hCLO.le)
        _ ≤ C_LO * (5 * Real.log (d : ℝ) * (1 + |t|)) := mul_le_mul_of_nonneg_left h5 hCLO.le
        _ = 5 * C_LO * Real.log (d : ℝ) * (1 + |t|) := by ring
    have ht_decay : (1 + |t|) * (1 + |t|) ^ (-4 : ℝ) ≤ (1 + t ^ 2)⁻¹ := by
      have h1t_pos : 0 < 1 + |t| := by positivity
      have hprod : (1 + |t|) * (1 + |t|) ^ (-4 : ℝ) = (1 + |t|) ^ (-3 : ℝ) := by
        rw [show (-3 : ℝ) = 1 + (-4 : ℝ) by norm_num, Real.rpow_add h1t_pos, Real.rpow_one]
      have hinv : (1 + |t|) ^ (-2 : ℝ) ≤ (1 + t ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg h1t_pos.le, Real.rpow_natCast]
        exact inv_anti₀ (by positivity) (by nlinarith [sq_abs t, abs_nonneg t])
      exact hprod.trans_le ((Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t])
        (by norm_num)).trans hinv)
    calc ‖-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
            rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))‖ *
          ‖bilatLaplace (narrowWeight h) (-(-1 / 2 + (t : ℂ) * Complex.I) * (Real.log x : ℂ))‖
        ≤ (5 * C_LO * Real.log (d : ℝ) * (1 + |t|)) *
            (x ^ (-(1 / 2 : ℝ)) * (96 * Δ) ^ 4 * (1 + |t|) ^ (-4 : ℝ)) :=
          mul_le_mul hld' (norm_bilatLaplace_narrowWeight_neg_half hx hΔ t)
            (norm_nonneg _) (by positivity)
      _ = K_int * ((1 + |t|) * (1 + |t|) ^ (-4 : ℝ)) := by dsimp only [K_int]; ring
      _ ≤ K_int * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_left ht_decay (by positivity)
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  calc ‖∑ χ : RayClassCharacter (ratModulus d hd), _‖
      ≤ ∑ χ : RayClassCharacter (ratModulus d hd), _ := norm_sum_le _ _
    _ ≤ ∑ _χ : RayClassCharacter (ratModulus d hd), (2 * Real.pi)⁻¹ * (K_int * Real.pi) :=
        Finset.sum_le_sum fun χ _ ↦ by
          rw [norm_mul, norm_character_inv_apply, one_mul, norm_mul, norm_inv,
            Complex.norm_real, Real.norm_of_nonneg hpi_pos.le]
          exact mul_le_mul_of_nonneg_left (hsingle χ) (inv_nonneg.mpr hpi_pos.le)
    _ = (Fintype.card (RayClassCharacter (ratModulus d hd)) : ℝ) * (K_int / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; congr 1
        field_simp [Real.pi_ne_zero]
    _ ≤ (d : ℝ) * (K_int / 2) := by
        rw [card_rayClassCharacter_ratModulus hd]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le d)) (by positivity)
    _ ≤ 3 * C_LO * (d : ℝ) * Real.log (d : ℝ) * (96 * Δ) ^ 4 * x ^ (-(1 / 2 : ℝ)) := by
        dsimp only [K_int]; linarith [show 0 ≤ C_LO * (d : ℝ) * Real.log (d : ℝ) *
          (96 * Δ) ^ 4 * x ^ (-(1 / 2 : ℝ)) by positivity]

/-! ### Section 3: 3-Region Zero-Sum Bound via `weiss_zero_density_with_repulsion` -/

/-- Sum of `analyticOrderNatAt (rayClassHeckeL χ) ρ` over any `s : Finset ℂ` contained in a
bounded region `R ⊆ criticalStrip` is bounded by `TauCeti.zeroCount (rayClassHeckeL χ) Set.univ R`. -/
private lemma sum_analyticOrderNatAt_le_zeroCount {d : ℕ} (hd : d ≠ 0)
    (χ : RayClassCharacter (ratModulus d hd)) {R : Set ℂ}
    (hR_sub : R ⊆ criticalStrip) (hR_bdd : Bornology.IsBounded R)
    (s : Finset ℂ) (hs : ∀ ρ ∈ s, ρ ∈ R) :
    (∑ ρ ∈ s, analyticOrderNatAt (rayClassHeckeL χ) ρ : ℕ) ≤
      TauCeti.zeroCount (rayClassHeckeL χ) Set.univ R := by
  classical
  have hfin : (R ∩ Function.support fun z ↦
      (MeromorphicOn.divisor (rayClassHeckeL χ) Set.univ z).toNat).Finite :=
    TauCeti.zeroCount_support_finite
      (MeromorphicOn.divisor_finite_inter_support (f := rayClassHeckeL χ) hR_bdd (subset_univ _))
  rw [TauCeti.zeroCount_def, finsum_mem_eq_sum _ hfin]
  have hconv : ∀ ρ ∈ s, analyticOrderNatAt (rayClassHeckeL χ) ρ =
      (MeromorphicOn.divisor (rayClassHeckeL χ) Set.univ ρ).toNat := fun ρ hρ ↦ by
    have hcs := (mem_criticalStrip_iff _).mp (hR_sub (hs ρ hρ))
    have hne1 : ρ ≠ 1 := fun h1 ↦ by subst h1; norm_num at hcs
    exact (divisor_toNat_rayClassHeckeL χ hne1).symm
  rw [Finset.sum_congr rfl hconv]
  set s' := s.filter fun ρ ↦ (MeromorphicOn.divisor (rayClassHeckeL χ) Set.univ ρ).toNat ≠ 0
  have hsf : ∑ ρ ∈ s, (MeromorphicOn.divisor (rayClassHeckeL χ) Set.univ ρ).toNat =
      ∑ ρ ∈ s', (MeromorphicOn.divisor (rayClassHeckeL χ) Set.univ ρ).toNat := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun ρ _ ↦ by
      by_cases h0 : (MeromorphicOn.divisor (rayClassHeckeL χ) Set.univ ρ).toNat = 0 <;> simp [h0]
  rw [hsf]
  refine Finset.sum_le_sum_of_subset fun ρ hρ ↦ ?_
  obtain ⟨hρs, hne0⟩ := Finset.mem_filter.mp hρ
  exact hfin.mem_toFinset.mpr ⟨hs ρ hρs, hne0⟩

/-- Same bound when `R ⊆ zeroBox σ T` (possibly containing points on `Re = 1`, excluded by `hs`). -/
private lemma sum_analyticOrderNatAt_le_zeroCount_of_ne_one {d : ℕ} (hd : d ≠ 0)
    (χ : RayClassCharacter (ratModulus d hd)) {R : Set ℂ} (hR_bdd : Bornology.IsBounded R)
    (s : Finset ℂ) (hs : ∀ ρ ∈ s, ρ ∈ R ∧ ρ ≠ 1) :
    (∑ ρ ∈ s, analyticOrderNatAt (rayClassHeckeL χ) ρ : ℕ) ≤
      TauCeti.zeroCount (rayClassHeckeL χ) Set.univ R := by
  classical
  have hfin : (R ∩ Function.support fun z ↦
      (MeromorphicOn.divisor (rayClassHeckeL χ) Set.univ z).toNat).Finite :=
    TauCeti.zeroCount_support_finite
      (MeromorphicOn.divisor_finite_inter_support (f := rayClassHeckeL χ) hR_bdd (subset_univ _))
  rw [TauCeti.zeroCount_def, finsum_mem_eq_sum _ hfin]
  have hconv : ∀ ρ ∈ s, analyticOrderNatAt (rayClassHeckeL χ) ρ =
      (MeromorphicOn.divisor (rayClassHeckeL χ) Set.univ ρ).toNat := fun ρ hρ ↦
    (divisor_toNat_rayClassHeckeL χ (hs ρ hρ).2).symm
  rw [Finset.sum_congr rfl hconv]
  set s' := s.filter fun ρ ↦ (MeromorphicOn.divisor (rayClassHeckeL χ) Set.univ ρ).toNat ≠ 0
  have hsf : ∑ ρ ∈ s, (MeromorphicOn.divisor (rayClassHeckeL χ) Set.univ ρ).toNat =
      ∑ ρ ∈ s', (MeromorphicOn.divisor (rayClassHeckeL χ) Set.univ ρ).toNat := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun ρ _ ↦ by
      by_cases h0 : (MeromorphicOn.divisor (rayClassHeckeL χ) Set.univ ρ).toNat = 0 <;> simp [h0]
  rw [hsf]
  refine Finset.sum_le_sum_of_subset fun ρ hρ ↦ ?_
  obtain ⟨hρs, hne0⟩ := Finset.mem_filter.mp hρ
  exact hfin.mem_toFinset.mpr ⟨(hs ρ hρs).1, hne0⟩

private lemma isBounded_criticalHorizontalBand_aux (t T : ℝ) :
    Bornology.IsBounded (criticalHorizontalBand t T) := by
  refine (isBounded_zeroBox 0 (|t| + max T 0)).subset fun z hz ↦ ?_
  rw [mem_criticalHorizontalBand_iff] at hz
  rw [mem_zeroBox_iff]
  refine ⟨hz.1.le, hz.2.1.le, ?_⟩
  have h1 : |z.im| - |t| ≤ |z.im - t| := abs_sub_abs_le_abs_sub z.im t
  linarith [hz.2.2, le_max_left T 0]

/-- Elementary telescoping bound: for `2 ≤ N`, `∑ k ∈ Icc N M, 1 / ((k : ℝ) * (k - 1)) ≤ 1 / (N - 1)`. -/
private lemma sum_inv_mul_pred_le (N M : ℕ) (hN : 2 ≤ N) :
    ∑ k ∈ Finset.Icc N M, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 / ((N : ℝ) - 1) := by
  by_cases hNM : M < N
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    positivity
  · push Not at hNM
    have htele : ∀ n : ℕ, N ≤ n →
        ∑ k ∈ Finset.Icc N n, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) =
          1 / ((N : ℝ) - 1) - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        rw [Finset.Icc_self, Finset.sum_singleton]
        have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
        have hN1 : (N : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
        field_simp [hN0, hN1]; ring
      | succ m hm ih =>
        rw [show Finset.Icc N (m + 1) = insert (m + 1) (Finset.Icc N m) by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
        have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hm1' : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
        rw [hm1']; field_simp [hm0, hm1]; push_cast; ring
    rw [htele M hNM]
    have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith

/-- Region A (Tail `|ρ.im| > T₁`): pure band count + 4th-power kernel decay on any `S : Finset ℂ`. -/
private lemma zero_sum_regionA_le {d : ℕ} (hd : d ≠ 0) (hd2 : 2 ≤ d)
    {C_LO x Δ T₁ : ℝ} (hCLO : 0 < C_LO) (hx : 1 < x) (hΔ : 2 ≤ Δ) (hT₁ : 4 ≤ T₁)
    (hband : ∀ (χ : RayClassCharacter (ratModulus d hd)) (t : ℝ),
      (rayClassBandZeroCount χ t 1 : ℝ) ≤
        C_LO * (Real.log ((NumberField.discr ℚ).natAbs * Ideal.absNorm
            (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) +
          (Module.finrank ℚ ℚ : ℝ) * Real.log (|t| + 3)))
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ ∈ criticalStrip ∧ T₁ < |ρ.im|) :
    let h : ℝ := 1 / (2 * Δ * Real.log x)
    ∑ χ : RayClassCharacter (ratModulus d hd),
      ∑ ρ ∈ S, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
        ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖ ≤
      16 * C_LO * (d : ℝ) * (Real.log (d : ℝ) + 1) * (16 * Δ) ^ 4 * x / T₁ ^ 2 := by
  classical
  intro h
  set N : ℕ := ⌊T₁⌋₊
  have hN4 : 4 ≤ N := Nat.le_floor (by exact_mod_cast hT₁)
  have hN_ge : T₁ / 2 ≤ (N : ℝ) := by
    have h1 := Nat.sub_one_lt_floor T₁
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hband_bd (χ : RayClassCharacter (ratModulus d hd)) (t : ℝ) :
      (rayClassBandZeroCount χ t 1 : ℝ) ≤ C_LO * (Real.log (d : ℝ) + Real.log (|t| + 3)) := by
    have h1 := hband χ t
    rw [NumberField.discr_rat, Int.natAbs_one, Nat.cast_one, one_mul,
      Module.finrank_self, Nat.cast_one, one_mul] at h1
    have hcond_le : Real.log (Ideal.absNorm
        (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) ≤ Real.log (d : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr <| Nat.pos_of_ne_zero <|
        mt Ideal.absNorm_eq_zero_iff.mp
          (PrimitiveRayClassCharacter.of χ).conductor.finitePart_ne_zero)
        (Nat.cast_le.mpr (absNorm_conductor_of_le_ratModulus hd χ))
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add hcond_le le_rfl) hCLO.le)
  set M : ℕ := S.sup (fun ρ ↦ ⌊|ρ.im|⌋₊)
  have hsingle (χ : RayClassCharacter (ratModulus d hd)) :
      ∑ ρ ∈ S, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
        ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖ ≤
      16 * C_LO * (Real.log (d : ℝ) + 1) * (16 * Δ) ^ 4 * x / T₁ ^ 2 := by
    have hmaps : ∀ ρ ∈ S, ⌊|ρ.im|⌋₊ ∈ Finset.Icc N M := fun ρ hρ ↦
      Finset.mem_Icc.mpr ⟨Nat.floor_mono (hS ρ hρ).2.le,
        Finset.le_sup (f := fun ρ : ℂ ↦ ⌊|ρ.im|⌋₊) hρ⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber (k : ℕ) (hk : k ∈ Finset.Icc N M) :
        ∑ ρ ∈ S.filter (fun ρ ↦ ⌊|ρ.im|⌋₊ = k),
          (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
            ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖ ≤
        2 * C_LO * (Real.log (d : ℝ) + Real.log ((k : ℝ) + 3)) *
          (x * (16 * Δ / (k : ℝ)) ^ 4) := by
      have hk4 : 4 ≤ k := le_trans hN4 (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      set Fk := S.filter (fun ρ ↦ ⌊|ρ.im|⌋₊ = k)
      have hterm (ρ : ℂ) (hρ : ρ ∈ Fk) :
          ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖ ≤
            x * (16 * Δ / (k : ℝ)) ^ 4 := by
        obtain ⟨hρS, hfk⟩ := Finset.mem_filter.mp hρ
        have hcs := (mem_criticalStrip_iff _).mp (hS ρ hρS).1
        have hkim : (k : ℝ) ≤ |ρ.im| := hfk ▸ Nat.floor_le (abs_nonneg ρ.im)
        have hnorm : (k : ℝ) ≤ ‖ρ‖ := hkim.trans (Complex.abs_im_le_norm ρ)
        have hρ0 : ρ ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hk_pos hnorm).ne'
        have hxre : x ^ ρ.re ≤ x := by
          simpa using Real.rpow_le_rpow_of_exponent_le hx.le hcs.2.le
        have hdec := norm_bilatLaplace_narrowWeight_decay hx hΔ hcs.1.le hρ0
        have hdiv : 16 * Δ / ‖ρ‖ ≤ 16 * Δ / (k : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hk_pos hnorm
        exact hdec.trans (mul_le_mul hxre (pow_le_pow_left₀ (by positivity) hdiv 4)
          (by positivity) (by linarith))
      have hsum_le : ∑ ρ ∈ Fk, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
            ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖ ≤
          (∑ ρ ∈ Fk, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) *
            (x * (16 * Δ / (k : ℝ)) ^ 4) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun ρ hρ ↦ mul_le_mul_of_nonneg_left (hterm ρ hρ) (Nat.cast_nonneg _)
      set Fk_pos := Fk.filter (fun ρ ↦ 0 ≤ ρ.im)
      set Fk_neg := Fk.filter (fun ρ ↦ ¬ 0 ≤ ρ.im)
      have hsplit : ∑ ρ ∈ Fk, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℕ) =
          (∑ ρ ∈ Fk_pos, analyticOrderNatAt (rayClassHeckeL χ) ρ) +
          (∑ ρ ∈ Fk_neg, analyticOrderNatAt (rayClassHeckeL χ) ρ) :=
        (Finset.sum_filter_add_sum_filter_not Fk (fun ρ ↦ 0 ≤ ρ.im) _).symm
      have hcnt_pos : (∑ ρ ∈ Fk_pos, analyticOrderNatAt (rayClassHeckeL χ) ρ : ℕ) ≤
          rayClassBandZeroCount χ (k : ℝ) 1 := by
        rw [rayClassBandZeroCount_def]
        refine sum_analyticOrderNatAt_le_zeroCount hd χ
          (fun z hz ↦ (mem_criticalStrip_iff _).mpr
            ⟨((mem_criticalHorizontalBand_iff _ _ _).mp hz).1,
             ((mem_criticalHorizontalBand_iff _ _ _).mp hz).2.1⟩)
          (isBounded_criticalHorizontalBand_aux (k : ℝ) 1) Fk_pos fun ρ hρ ↦ ?_
        obtain ⟨hρF, him0⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hρS, hfk⟩ := Finset.mem_filter.mp hρF
        have hcs := (mem_criticalStrip_iff _).mp (hS ρ hρS).1
        have hfl := Nat.floor_le (abs_nonneg ρ.im)
        have hlt := Nat.lt_floor_add_one |ρ.im|
        rw [hfk, abs_of_nonneg him0] at hfl hlt
        exact (mem_criticalHorizontalBand_iff _ _ _).mpr
          ⟨hcs.1, hcs.2, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      have hcnt_neg : (∑ ρ ∈ Fk_neg, analyticOrderNatAt (rayClassHeckeL χ) ρ : ℕ) ≤
          rayClassBandZeroCount χ (-(k : ℝ)) 1 := by
        rw [rayClassBandZeroCount_def]
        refine sum_analyticOrderNatAt_le_zeroCount hd χ
          (fun z hz ↦ (mem_criticalStrip_iff _).mpr
            ⟨((mem_criticalHorizontalBand_iff _ _ _).mp hz).1,
             ((mem_criticalHorizontalBand_iff _ _ _).mp hz).2.1⟩)
          (isBounded_criticalHorizontalBand_aux (-(k : ℝ)) 1) Fk_neg fun ρ hρ ↦ ?_
        obtain ⟨hρF, him0⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hρS, hfk⟩ := Finset.mem_filter.mp hρF
        have hcs := (mem_criticalStrip_iff _).mp (hS ρ hρS).1
        have him_lt : ρ.im < 0 := lt_of_not_ge him0
        have hfl := Nat.floor_le (abs_nonneg ρ.im)
        have hlt := Nat.lt_floor_add_one |ρ.im|
        rw [hfk, abs_of_neg him_lt] at hfl hlt
        exact (mem_criticalHorizontalBand_iff _ _ _).mpr
          ⟨hcs.1, hcs.2, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      have hcnt_tot : (∑ ρ ∈ Fk, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) ≤
          2 * C_LO * (Real.log (d : ℝ) + Real.log ((k : ℝ) + 3)) := by
        have hnat : (∑ ρ ∈ Fk, analyticOrderNatAt (rayClassHeckeL χ) ρ : ℕ) ≤
            rayClassBandZeroCount χ (k : ℝ) 1 + rayClassBandZeroCount χ (-(k : ℝ)) 1 := by
          rw [hsplit]; exact Nat.add_le_add hcnt_pos hcnt_neg
        have hcast : (∑ ρ ∈ Fk, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) ≤
            (rayClassBandZeroCount χ (k : ℝ) 1 : ℝ) + (rayClassBandZeroCount χ (-(k : ℝ)) 1 : ℝ) := by
          exact_mod_cast hnat
        have hb1 := hband_bd χ (k : ℝ)
        have hb2 := hband_bd χ (-(k : ℝ))
        rw [abs_of_nonneg hk_pos.le] at hb1
        rw [abs_neg, abs_of_nonneg hk_pos.le] at hb2
        linarith
      exact hsum_le.trans (mul_le_mul_of_nonneg_right hcnt_tot (by positivity))
    have hterm_k (k : ℕ) (hk : k ∈ Finset.Icc N M) :
        2 * C_LO * (Real.log (d : ℝ) + Real.log ((k : ℝ) + 3)) * (x * (16 * Δ / (k : ℝ)) ^ 4) ≤
        (4 * C_LO * (Real.log (d : ℝ) + 1) * (16 * Δ) ^ 4 * x / (N : ℝ)) *
          (1 / ((k : ℝ) * ((k : ℝ) - 1))) := by
      have hkN : N ≤ k := (Finset.mem_Icc.mp hk).1
      have hk4 : 4 ≤ k := le_trans hN4 hkN
      have hkR : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
      have hk4R : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
      have hlogk : Real.log ((k : ℝ) + 3) ≤ 2 * (k : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 3)]
      have hfac1 : Real.log (d : ℝ) + Real.log ((k : ℝ) + 3) ≤ 2 * (Real.log (d : ℝ) + 1) * (k : ℝ) := by
        nlinarith
      have hk_inv : (k : ℝ) / (k : ℝ) ^ 4 ≤ (1 / (N : ℝ)) * (1 / ((k : ℝ) * ((k : ℝ) - 1))) := by
        have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
        rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (N : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by nlinarith
        have h2 : (k : ℝ) * ((N : ℝ) * ((k : ℝ) * ((k : ℝ) - 1))) =
            (k : ℝ) ^ 2 * ((N : ℝ) * ((k : ℝ) - 1)) := by ring
        rw [h2]; nlinarith [pow_nonneg (show 0 ≤ (k : ℝ) by linarith) 2]
      calc 2 * C_LO * (Real.log (d : ℝ) + Real.log ((k : ℝ) + 3)) * (x * (16 * Δ / (k : ℝ)) ^ 4)
          ≤ 2 * C_LO * (2 * (Real.log (d : ℝ) + 1) * (k : ℝ)) * (x * (16 * Δ / (k : ℝ)) ^ 4) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfac1 (by positivity)) (by positivity)
        _ = (4 * C_LO * (Real.log (d : ℝ) + 1) * (16 * Δ) ^ 4 * x) * ((k : ℝ) / (k : ℝ) ^ 4) := by
            rw [div_pow]; ring
        _ ≤ (4 * C_LO * (Real.log (d : ℝ) + 1) * (16 * Δ) ^ 4 * x) *
              ((1 / (N : ℝ)) * (1 / ((k : ℝ) * ((k : ℝ) - 1)))) :=
            mul_le_mul_of_nonneg_left hk_inv (by positivity)
        _ = _ := by ring
    have hsum1 := (Finset.sum_le_sum hfiber).trans (Finset.sum_le_sum hterm_k)
    rw [← Finset.mul_sum] at hsum1
    have htele := sum_inv_mul_pred_le N M (by omega)
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
      linarith
    have hN_sq : 4 / T₁ ^ 2 ≥ 1 / ((N : ℝ) * ((N : ℝ) - 1)) := by
      have hNm1 : T₁ / 2 ≤ (N : ℝ) - 1 := by
        have h1 := Nat.sub_one_lt_floor T₁
        have h4 : (4 : ℝ) ≤ T₁ := hT₁
        linarith
      have hN1 : (N : ℝ) - 1 ≥ T₁ / 2 := hNm1
      have hprod : T₁ ^ 2 / 4 ≤ (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
      rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
    calc ∑ k ∈ Finset.Icc N M, ∑ ρ ∈ S.filter (fun ρ ↦ ⌊|ρ.im|⌋₊ = k), _
        ≤ (4 * C_LO * (Real.log (d : ℝ) + 1) * (16 * Δ) ^ 4 * x / (N : ℝ)) * (1 / ((N : ℝ) - 1)) :=
          hsum1.trans (mul_le_mul_of_nonneg_left htele (by positivity))
      _ = (4 * C_LO * (Real.log (d : ℝ) + 1) * (16 * Δ) ^ 4 * x) * (1 / ((N : ℝ) * ((N : ℝ) - 1))) := by
          field_simp [hN_pos.ne', hN1_pos.ne']
      _ ≤ (4 * C_LO * (Real.log (d : ℝ) + 1) * (16 * Δ) ^ 4 * x) * (4 / T₁ ^ 2) :=
          mul_le_mul_of_nonneg_left hN_sq (by positivity)
      _ = 16 * C_LO * (Real.log (d : ℝ) + 1) * (16 * Δ) ^ 4 * x / T₁ ^ 2 := by ring
  calc ∑ χ : RayClassCharacter (ratModulus d hd), _
      ≤ ∑ _χ : RayClassCharacter (ratModulus d hd),
          16 * C_LO * (Real.log (d : ℝ) + 1) * (16 * Δ) ^ 4 * x / T₁ ^ 2 :=
        Finset.sum_le_sum fun χ _ ↦ hsingle χ
    _ = (Fintype.card (RayClassCharacter (ratModulus d hd)) : ℝ) *
          (16 * C_LO * (Real.log (d : ℝ) + 1) * (16 * Δ) ^ 4 * x / T₁ ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (d : ℝ) * (16 * C_LO * (Real.log (d : ℝ) + 1) * (16 * Δ) ^ 4 * x / T₁ ^ 2) := by
        rw [card_rayClassCharacter_ratModulus hd]
        have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le d)) (by positivity)
    _ = _ := by ring

/-- Region B (`|ρ.im| ≤ T₁`, `0 < ρ.re < 1 - δ₀`): pure band count + `x^(1 - δ₀)`. -/
private lemma zero_sum_regionB_le {d : ℕ} (hd : d ≠ 0) (hd2 : 2 ≤ d)
    {C_LO δ₀ x Δ T₁ : ℝ} (hCLO : 0 < C_LO) (_hδ₀ : 0 < δ₀) (hx : 1 < x) (hΔ : 2 ≤ Δ) (hT₁ : 4 ≤ T₁)
    (hband : ∀ (χ : RayClassCharacter (ratModulus d hd)) (t : ℝ),
      (rayClassBandZeroCount χ t 1 : ℝ) ≤
        C_LO * (Real.log ((NumberField.discr ℚ).natAbs * Ideal.absNorm
            (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) +
          (Module.finrank ℚ ℚ : ℝ) * Real.log (|t| + 3)))
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ ∈ criticalStrip ∧ |ρ.im| ≤ T₁ ∧ ρ.re < 1 - δ₀) :
    let h : ℝ := 1 / (2 * Δ * Real.log x)
    ∑ χ : RayClassCharacter (ratModulus d hd),
      ∑ ρ ∈ S, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
        ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖ ≤
      4 * C_LO * (d : ℝ) * T₁ * (Real.log (d : ℝ) + Real.log (T₁ + 3)) * x ^ (1 - δ₀) := by
  classical
  intro h
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hh : 0 < h := by dsimp only [h]; positivity
  set N : ℕ := ⌊T₁⌋₊
  have hN_le : (N : ℝ) ≤ T₁ := Nat.floor_le (by linarith)
  have hband_bd (χ : RayClassCharacter (ratModulus d hd)) (t : ℝ) :
      (rayClassBandZeroCount χ t 1 : ℝ) ≤ C_LO * (Real.log (d : ℝ) + Real.log (|t| + 3)) := by
    have h1 := hband χ t
    rw [NumberField.discr_rat, Int.natAbs_one, Nat.cast_one, one_mul,
      Module.finrank_self, Nat.cast_one, one_mul] at h1
    have hcond_le : Real.log (Ideal.absNorm
        (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) ≤ Real.log (d : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr <| Nat.pos_of_ne_zero <|
        mt Ideal.absNorm_eq_zero_iff.mp
          (PrimitiveRayClassCharacter.of χ).conductor.finitePart_ne_zero)
        (Nat.cast_le.mpr (absNorm_conductor_of_le_ratModulus hd χ))
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add hcond_le le_rfl) hCLO.le)
  have hsingle (χ : RayClassCharacter (ratModulus d hd)) :
      ∑ ρ ∈ S, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
        ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖ ≤
      4 * C_LO * T₁ * (Real.log (d : ℝ) + Real.log (T₁ + 3)) * x ^ (1 - δ₀) := by
    have hmaps : ∀ ρ ∈ S, ⌊|ρ.im|⌋₊ ∈ Finset.Icc 0 N := fun ρ hρ ↦
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.floor_mono (hS ρ hρ).2.1⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber (k : ℕ) (hk : k ∈ Finset.Icc 0 N) :
        ∑ ρ ∈ S.filter (fun ρ ↦ ⌊|ρ.im|⌋₊ = k),
          (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
            ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖ ≤
        2 * C_LO * (Real.log (d : ℝ) + Real.log (T₁ + 3)) * x ^ (1 - δ₀) := by
      set Fk := S.filter (fun ρ ↦ ⌊|ρ.im|⌋₊ = k)
      have hterm (ρ : ℂ) (hρ : ρ ∈ Fk) :
          ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖ ≤ x ^ (1 - δ₀) := by
        obtain ⟨hρS, _⟩ := Finset.mem_filter.mp hρ
        exact (norm_bilatLaplace_narrowWeight_le_rpow hh hx
          ((mem_criticalStrip_iff _).mp (hS ρ hρS).1).1.le).trans
          (Real.rpow_le_rpow_of_exponent_le hx.le (hS ρ hρS).2.2.le)
      have hsum_le : ∑ ρ ∈ Fk, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
            ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖ ≤
          (∑ ρ ∈ Fk, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) * x ^ (1 - δ₀) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun ρ hρ ↦ mul_le_mul_of_nonneg_left (hterm ρ hρ) (Nat.cast_nonneg _)
      set Fk_pos := Fk.filter (fun ρ ↦ 0 ≤ ρ.im)
      set Fk_neg := Fk.filter (fun ρ ↦ ¬ 0 ≤ ρ.im)
      have hsplit : ∑ ρ ∈ Fk, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℕ) =
          (∑ ρ ∈ Fk_pos, analyticOrderNatAt (rayClassHeckeL χ) ρ) +
          (∑ ρ ∈ Fk_neg, analyticOrderNatAt (rayClassHeckeL χ) ρ) :=
        (Finset.sum_filter_add_sum_filter_not Fk (fun ρ ↦ 0 ≤ ρ.im) _).symm
      have hcnt_pos : (∑ ρ ∈ Fk_pos, analyticOrderNatAt (rayClassHeckeL χ) ρ : ℕ) ≤
          rayClassBandZeroCount χ (k : ℝ) 1 := by
        rw [rayClassBandZeroCount_def]
        refine sum_analyticOrderNatAt_le_zeroCount hd χ
          (fun z hz ↦ (mem_criticalStrip_iff _).mpr
            ⟨((mem_criticalHorizontalBand_iff _ _ _).mp hz).1,
             ((mem_criticalHorizontalBand_iff _ _ _).mp hz).2.1⟩)
          (isBounded_criticalHorizontalBand_aux (k : ℝ) 1) Fk_pos fun ρ hρ ↦ ?_
        obtain ⟨hρF, him0⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hρS, hfk⟩ := Finset.mem_filter.mp hρF
        have hcs := (mem_criticalStrip_iff _).mp (hS ρ hρS).1
        have hfl := Nat.floor_le (abs_nonneg ρ.im)
        have hlt := Nat.lt_floor_add_one |ρ.im|
        rw [hfk, abs_of_nonneg him0] at hfl hlt
        exact (mem_criticalHorizontalBand_iff _ _ _).mpr
          ⟨hcs.1, hcs.2, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      have hcnt_neg : (∑ ρ ∈ Fk_neg, analyticOrderNatAt (rayClassHeckeL χ) ρ : ℕ) ≤
          rayClassBandZeroCount χ (-(k : ℝ)) 1 := by
        rw [rayClassBandZeroCount_def]
        refine sum_analyticOrderNatAt_le_zeroCount hd χ
          (fun z hz ↦ (mem_criticalStrip_iff _).mpr
            ⟨((mem_criticalHorizontalBand_iff _ _ _).mp hz).1,
             ((mem_criticalHorizontalBand_iff _ _ _).mp hz).2.1⟩)
          (isBounded_criticalHorizontalBand_aux (-(k : ℝ)) 1) Fk_neg fun ρ hρ ↦ ?_
        obtain ⟨hρF, him0⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hρS, hfk⟩ := Finset.mem_filter.mp hρF
        have hcs := (mem_criticalStrip_iff _).mp (hS ρ hρS).1
        have him_lt : ρ.im < 0 := lt_of_not_ge him0
        have hfl := Nat.floor_le (abs_nonneg ρ.im)
        have hlt := Nat.lt_floor_add_one |ρ.im|
        rw [hfk, abs_of_neg him_lt] at hfl hlt
        exact (mem_criticalHorizontalBand_iff _ _ _).mpr
          ⟨hcs.1, hcs.2, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      have hk_le : (k : ℝ) ≤ T₁ := (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans hN_le
      have hlogk : Real.log ((k : ℝ) + 3) ≤ Real.log (T₁ + 3) :=
        Real.log_le_log (by positivity) (by linarith)
      have hcnt_tot : (∑ ρ ∈ Fk, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) ≤
          2 * C_LO * (Real.log (d : ℝ) + Real.log (T₁ + 3)) := by
        have hnat : (∑ ρ ∈ Fk, analyticOrderNatAt (rayClassHeckeL χ) ρ : ℕ) ≤
            rayClassBandZeroCount χ (k : ℝ) 1 + rayClassBandZeroCount χ (-(k : ℝ)) 1 := by
          rw [hsplit]; exact Nat.add_le_add hcnt_pos hcnt_neg
        have hcast : (∑ ρ ∈ Fk, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) ≤
            (rayClassBandZeroCount χ (k : ℝ) 1 : ℝ) + (rayClassBandZeroCount χ (-(k : ℝ)) 1 : ℝ) := by
          exact_mod_cast hnat
        have hb1 := hband_bd χ (k : ℝ)
        have hb2 := hband_bd χ (-(k : ℝ))
        rw [abs_of_nonneg (Nat.cast_nonneg k)] at hb1
        rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k)] at hb2
        nlinarith [hlogk]
      exact hsum_le.trans (mul_le_mul_of_nonneg_right hcnt_tot (Real.rpow_nonneg (by linarith) _))
    have hcard_le : ((Finset.Icc 0 N).card : ℝ) ≤ 2 * T₁ := by
      rw [Nat.card_Icc, Nat.sub_zero]; push_cast; linarith
    have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
    have hlogT_nn : 0 ≤ Real.log (T₁ + 3) := Real.log_nonneg (by linarith)
    calc ∑ k ∈ Finset.Icc 0 N, ∑ ρ ∈ S.filter (fun ρ ↦ ⌊|ρ.im|⌋₊ = k), _
        ≤ ∑ _k ∈ Finset.Icc 0 N, 2 * C_LO * (Real.log (d : ℝ) + Real.log (T₁ + 3)) * x ^ (1 - δ₀) :=
          Finset.sum_le_sum hfiber
      _ = ((Finset.Icc 0 N).card : ℝ) *
            (2 * C_LO * (Real.log (d : ℝ) + Real.log (T₁ + 3)) * x ^ (1 - δ₀)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * T₁) * (2 * C_LO * (Real.log (d : ℝ) + Real.log (T₁ + 3)) * x ^ (1 - δ₀)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 4 * C_LO * T₁ * (Real.log (d : ℝ) + Real.log (T₁ + 3)) * x ^ (1 - δ₀) := by ring
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
  have hlogT_nn : 0 ≤ Real.log (T₁ + 3) := Real.log_nonneg (by linarith)
  calc ∑ χ : RayClassCharacter (ratModulus d hd), _
      ≤ ∑ _χ : RayClassCharacter (ratModulus d hd),
          4 * C_LO * T₁ * (Real.log (d : ℝ) + Real.log (T₁ + 3)) * x ^ (1 - δ₀) :=
        Finset.sum_le_sum fun χ _ ↦ hsingle χ
    _ = (Fintype.card (RayClassCharacter (ratModulus d hd)) : ℝ) *
          (4 * C_LO * T₁ * (Real.log (d : ℝ) + Real.log (T₁ + 3)) * x ^ (1 - δ₀)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (d : ℝ) * (4 * C_LO * T₁ * (Real.log (d : ℝ) + Real.log (T₁ + 3)) * x ^ (1 - δ₀)) := by
        rw [card_rayClassCharacter_ratModulus hd]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le d)) (by positivity)
    _ = _ := by ring

/-- Deuring–Heilbronn / Stark repulsion factor extracted from an optional exceptional zero. -/
private def repFactor {α : Type*} (x : ℝ) : Option (α × ℝ) → ℝ
  | none => 1
  | some (_, β₁) => min 1 ((1 - β₁) * Real.log x)

open Classical in
/-- Zero box with the optional exceptional zero removed from its character. -/
private def excZeroBox {d : ℕ} (hd : d ≠ 0)
    (exc : Option (RayClassCharacter (ratModulus d hd) × ℝ))
    (χ : RayClassCharacter (ratModulus d hd)) (σ T : ℝ) : Set ℂ :=
  match exc with
  | none => zeroBox σ T
  | some (χ₁, β₁) => if χ = χ₁ then zeroBox σ T \ {(β₁ : ℂ)} else zeroBox σ T

open Classical in
/-- Region C (`|ρ.im| ≤ T₁`, `1 - δ₀ ≤ ρ.re < 1`, excluding `exc`): sliced finite geometric sum
using `weiss_zero_density_with_repulsion` and Weiss ZFR! -/
private lemma zero_sum_regionC_le {d : ℕ} (hd : d ≠ 0) (hd2 : 2 ≤ d)
    {c_ZFR δ₀ C_ZDE c_ZDE x Δ T₁ D_rep : ℝ}
    (hc_ZFR : 0 < c_ZFR) (hδ₀ : 0 < δ₀) (hδ₀_lt : δ₀ < 1 / 2)
    (hC_ZDE : 0 < C_ZDE) (hc_ZDE : 1 ≤ c_ZDE) (hx : 1 < x) (hΔ : 2 ≤ Δ) (hT₁ : 4 ≤ T₁)
    (hM_le_x : (d : ℝ) * T₁ ≤ x) (hD_rep_nn : 0 ≤ D_rep)
    (hr_small : ((((d : ℝ) * T₁) ^ (2 * c_ZDE) / x) ^
      (c_ZFR / Real.log ((d : ℝ) * (T₁ + 3)))) ≤ 1 / (100 * C_ZDE + 100))
    (exc : Option (RayClassCharacter (ratModulus d hd) × ℝ))
    (hExc_zfr : ∀ (χ : RayClassCharacter (ratModulus d hd)) (ρ : ℂ),
      ρ ∈ criticalStrip → rayClassHeckeL χ ρ = 0 → exc ≠ some (χ, ρ.re) ∨ ρ.im ≠ 0 →
        c_ZFR / Real.log ((d : ℝ) * (|ρ.im| + 3)) ≤ 1 - ρ.re)
    (hZD_bound : ∀ σ : ℝ, 1 - δ₀ ≤ σ → σ < 1 →
      (∑ χ : RayClassCharacter (ratModulus d hd),
        TauCeti.zeroCount (rayClassHeckeL χ) Set.univ (excZeroBox hd exc χ σ T₁) : ℝ) ≤
      C_ZDE * D_rep * ((d : ℝ) * T₁) ^ (c_ZDE * (1 - σ)))
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ ∈ criticalStrip ∧ |ρ.im| ≤ T₁ ∧ 1 - δ₀ ≤ ρ.re) :
    let h : ℝ := 1 / (2 * Δ * Real.log x)
    ∑ χ : RayClassCharacter (ratModulus d hd),
      ∑ ρ ∈ S, (if exc = some (χ, ρ.re) ∧ ρ.im = 0 then (0 : ℝ)
        else (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
          ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖) ≤
      (1 / 50 : ℝ) * D_rep * x := by
  classical
  intro h
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hh : 0 < h := by dsimp only [h]; positivity
  set M₁ : ℝ := (d : ℝ) * T₁
  have hM₁_ge8 : 8 ≤ M₁ := by
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    dsimp only [M₁]; nlinarith
  have hM₁_pos : 0 < M₁ := by linarith
  have hlogM_pos : 0 < Real.log ((d : ℝ) * (T₁ + 3)) := by
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    exact Real.log_pos (by nlinarith)
  set η₁ : ℝ := c_ZFR / Real.log ((d : ℝ) * (T₁ + 3))
  have hη₁_pos : 0 < η₁ := div_pos hc_ZFR hlogM_pos
  set K : ℕ := ⌊δ₀ / η₁⌋₊
  set r : ℝ := (M₁ ^ (2 * c_ZDE) / x) ^ η₁
  have hr_nn : 0 ≤ r := Real.rpow_nonneg (by positivity) _
  have hr_le : r ≤ 1 / (100 * C_ZDE + 100) := hr_small
  have hr_le_half : r ≤ 1 / 2 := hr_le.trans <| by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let term (χ : RayClassCharacter (ratModulus d hd)) (ρ : ℂ) : ℝ :=
    if exc = some (χ, ρ.re) ∧ ρ.im = 0 then 0
    else (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
      ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖
  have hfilter_eq (χ : RayClassCharacter (ratModulus d hd)) :
      ∑ ρ ∈ S, term χ ρ =
      ∑ ρ ∈ S.filter (fun ρ ↦ ¬(exc = some (χ, ρ.re) ∧ ρ.im = 0) ∧
          0 < analyticOrderNatAt (rayClassHeckeL χ) ρ),
        (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
          ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    dsimp only [term]
    by_cases h1 : exc = some (χ, ρ.re) ∧ ρ.im = 0
    · simp [h1]
    · by_cases h2 : 0 < analyticOrderNatAt (rayClassHeckeL χ) ρ
      · simp [h1, h2]
      · have h0 : analyticOrderNatAt (rayClassHeckeL χ) ρ = 0 := by omega
        simp only [h1, h0, Nat.cast_zero, zero_mul, ↓reduceIte, ite_self]
  change ∑ χ : RayClassCharacter (ratModulus d hd), ∑ ρ ∈ S, term χ ρ ≤ _
  simp_rw [hfilter_eq]
  have hslice_maps (χ : RayClassCharacter (ratModulus d hd)) (ρ : ℂ)
      (hρ : ρ ∈ S.filter (fun ρ ↦ ¬(exc = some (χ, ρ.re) ∧ ρ.im = 0) ∧
        0 < analyticOrderNatAt (rayClassHeckeL χ) ρ)) :
      ⌊(1 - ρ.re) / η₁⌋₊ ∈ Finset.Icc 1 K := by
    obtain ⟨hρS, hnotexc, hordpos⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hcs, him_le, hre_ge⟩ := hS ρ hρS
    have hcs' := (mem_criticalStrip_iff _).mp hcs
    have hne1 : ρ ≠ 1 := fun h1 ↦ by subst h1; norm_num at hcs'
    have hzero : rayClassHeckeL χ ρ = 0 :=
      rayClassHeckeL_eq_zero_of_pos_analyticOrderNatAt χ hne1 hordpos
    have hne_exc : exc ≠ some (χ, ρ.re) ∨ ρ.im ≠ 0 := by tauto
    have hzfr := hExc_zfr χ ρ hcs hzero hne_exc
    have hlog_le : Real.log ((d : ℝ) * (|ρ.im| + 3)) ≤ Real.log ((d : ℝ) * (T₁ + 3)) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d))
    have hlog_pos_im : 0 < Real.log ((d : ℝ) * (|ρ.im| + 3)) := by
      have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      exact Real.log_pos (by nlinarith [abs_nonneg ρ.im])
    have hη_le : η₁ ≤ 1 - ρ.re :=
      (div_le_div_of_nonneg_left hc_ZFR.le hlog_pos_im hlog_le).trans hzfr
    refine Finset.mem_Icc.mpr ⟨Nat.le_floor (by simpa using (one_le_div hη₁_pos).mpr hη_le),
      Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hη₁_pos.le)⟩
  have hrewrite :
      ∑ χ : RayClassCharacter (ratModulus d hd),
        ∑ ρ ∈ S.filter (fun ρ ↦ ¬(exc = some (χ, ρ.re) ∧ ρ.im = 0) ∧
          0 < analyticOrderNatAt (rayClassHeckeL χ) ρ),
          (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
            ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖ =
      ∑ j ∈ Finset.Icc 1 K, ∑ χ : RayClassCharacter (ratModulus d hd),
        ∑ ρ ∈ (S.filter (fun ρ ↦ ¬(exc = some (χ, ρ.re) ∧ ρ.im = 0) ∧
            0 < analyticOrderNatAt (rayClassHeckeL χ) ρ)).filter
            (fun ρ ↦ ⌊(1 - ρ.re) / η₁⌋₊ = j),
          (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
            ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    exact (Finset.sum_fiberwise_of_maps_to (hslice_maps χ) _).symm
  rw [hrewrite]
  have hslice_le (j : ℕ) (hj : j ∈ Finset.Icc 1 K) :
      ∑ χ : RayClassCharacter (ratModulus d hd),
        ∑ ρ ∈ (S.filter (fun ρ ↦ ¬(exc = some (χ, ρ.re) ∧ ρ.im = 0) ∧
            0 < analyticOrderNatAt (rayClassHeckeL χ) ρ)).filter
            (fun ρ ↦ ⌊(1 - ρ.re) / η₁⌋₊ = j),
          (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
            ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖ ≤
      C_ZDE * D_rep * x * r ^ j := by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    set σj : ℝ := max (1 - δ₀) (1 - ((j + 1 : ℕ) : ℝ) * η₁)
    have hσj_lo : 1 - δ₀ ≤ σj := le_max_left _ _
    have hσj_lt1 : σj < 1 :=
      max_lt (by linarith) (sub_lt_self 1 (by positivity))
    have h1sub_σj : 1 - σj ≤ 2 * (j : ℝ) * η₁ := by
      have h1 : 1 - ((j + 1 : ℕ) : ℝ) * η₁ ≤ σj := le_max_right _ _
      have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      push_cast at h1; nlinarith
    have hper_χ (χ : RayClassCharacter (ratModulus d hd)) :
        ∑ ρ ∈ (S.filter (fun ρ ↦ ¬(exc = some (χ, ρ.re) ∧ ρ.im = 0) ∧
            0 < analyticOrderNatAt (rayClassHeckeL χ) ρ)).filter
            (fun ρ ↦ ⌊(1 - ρ.re) / η₁⌋₊ = j),
          (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
            ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖ ≤
        (TauCeti.zeroCount (rayClassHeckeL χ) Set.univ (excZeroBox hd exc χ σj T₁) : ℝ) *
          (x * x ^ (-(j : ℝ) * η₁)) := by
      set Fj := (S.filter (fun ρ ↦ ¬(exc = some (χ, ρ.re) ∧ ρ.im = 0) ∧
          0 < analyticOrderNatAt (rayClassHeckeL χ) ρ)).filter
          (fun ρ ↦ ⌊(1 - ρ.re) / η₁⌋₊ = j)
      have hwt (ρ : ℂ) (hρ : ρ ∈ Fj) :
          ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖ ≤ x * x ^ (-(j : ℝ) * η₁) := by
        obtain ⟨hρ1, hfj⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hρS, _, _⟩ := Finset.mem_filter.mp hρ1
        have hcs := (mem_criticalStrip_iff _).mp (hS ρ hρS).1
        have hfl : (j : ℝ) ≤ (1 - ρ.re) / η₁ :=
          hfj ▸ Nat.floor_le (div_nonneg (by linarith [hcs.2]) hη₁_pos.le)
        have hre_le : ρ.re ≤ 1 - (j : ℝ) * η₁ := by
          have := (le_div_iff₀ hη₁_pos).mp hfl; linarith
        have h1 := (norm_bilatLaplace_narrowWeight_le_rpow hh hx hcs.1.le).trans
          (Real.rpow_le_rpow_of_exponent_le hx.le hre_le)
        have h2 : x ^ (1 - (j : ℝ) * η₁) = x * x ^ (-(j : ℝ) * η₁) := by
          rw [show 1 - (j : ℝ) * η₁ = 1 + (-(j : ℝ) * η₁) by ring,
            Real.rpow_add (zero_lt_one.trans hx), Real.rpow_one]
        exact h1.trans_eq h2
      have hsum1 : ∑ ρ ∈ Fj, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
            ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖ ≤
          (∑ ρ ∈ Fj, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) * (x * x ^ (-(j : ℝ) * η₁)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun ρ hρ ↦ mul_le_mul_of_nonneg_left (hwt ρ hρ) (Nat.cast_nonneg _)
      have hcnt_nat : (∑ ρ ∈ Fj, analyticOrderNatAt (rayClassHeckeL χ) ρ : ℕ) ≤
          TauCeti.zeroCount (rayClassHeckeL χ) Set.univ (excZeroBox hd exc χ σj T₁) := by
        have hbdd : Bornology.IsBounded (excZeroBox hd exc χ σj T₁) := by
          cases exc with
          | none => exact isBounded_zeroBox σj T₁
          | some p =>
            dsimp only [excZeroBox]; split_ifs
            · exact (isBounded_zeroBox σj T₁).subset Set.sdiff_subset
            · exact isBounded_zeroBox σj T₁
        refine sum_analyticOrderNatAt_le_zeroCount_of_ne_one hd χ hbdd Fj fun ρ hρ ↦ ?_
        obtain ⟨hρ1, hfj⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hρS, hnotexc, _⟩ := Finset.mem_filter.mp hρ1
        obtain ⟨hcs, him_le, hre_ge⟩ := hS ρ hρS
        have hcs' := (mem_criticalStrip_iff _).mp hcs
        have hne1 : ρ ≠ 1 := fun h1 ↦ by subst h1; norm_num at hcs'
        have hlt : (1 - ρ.re) / η₁ < (j : ℝ) + 1 := by
          have := Nat.lt_floor_add_one ((1 - ρ.re) / η₁); rwa [hfj] at this
        have hre_ge2 : 1 - ((j + 1 : ℕ) : ℝ) * η₁ ≤ ρ.re := by
          have := (div_lt_iff₀ hη₁_pos).mp hlt; push_cast; linarith
        have hbox : ρ ∈ zeroBox σj T₁ :=
          (mem_zeroBox_iff _ _ _).mpr ⟨max_le hre_ge hre_ge2, hcs'.2.le, him_le⟩
        refine ⟨?_, hne1⟩
        cases hexc_eq : exc with
        | none => exact hbox
        | some p =>
          rcases p with ⟨χ₁, β₁⟩
          dsimp only [excZeroBox]; split_ifs with hχeq
          · refine ⟨hbox, fun hmem ↦ ?_⟩
            rw [Set.mem_singleton_iff] at hmem
            apply hnotexc
            rw [hexc_eq, hχeq, hmem]
            simp
          · exact hbox
      have hcnt_R : (∑ ρ ∈ Fj, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) ≤
          (TauCeti.zeroCount (rayClassHeckeL χ) Set.univ (excZeroBox hd exc χ σj T₁) : ℝ) := by
        exact_mod_cast hcnt_nat
      exact hsum1.trans (mul_le_mul_of_nonneg_right hcnt_R (by positivity))
    have hM_pow : M₁ ^ (c_ZDE * (1 - σj)) ≤ M₁ ^ (2 * c_ZDE * (j : ℝ) * η₁) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
    have hrj : M₁ ^ (2 * c_ZDE * (j : ℝ) * η₁) * x ^ (-(j : ℝ) * η₁) = r ^ j := by
      have hxpos : 0 < x := zero_lt_one.trans hx
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        Real.div_rpow (by positivity) hxpos.le, ← Real.rpow_mul hM₁_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg hxpos.le]
      congr 1
      · congr 1; ring
      · congr 1; ring
    calc ∑ χ : RayClassCharacter (ratModulus d hd),
          ∑ ρ ∈ (S.filter (fun ρ ↦ ¬(exc = some (χ, ρ.re) ∧ ρ.im = 0) ∧
              0 < analyticOrderNatAt (rayClassHeckeL χ) ρ)).filter
              (fun ρ ↦ ⌊(1 - ρ.re) / η₁⌋₊ = j),
            (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
              ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖
        ≤ ∑ χ : RayClassCharacter (ratModulus d hd),
            (TauCeti.zeroCount (rayClassHeckeL χ) Set.univ (excZeroBox hd exc χ σj T₁) : ℝ) *
              (x * x ^ (-(j : ℝ) * η₁)) := Finset.sum_le_sum fun χ _ ↦ hper_χ χ
      _ = (∑ χ : RayClassCharacter (ratModulus d hd),
            (TauCeti.zeroCount (rayClassHeckeL χ) Set.univ (excZeroBox hd exc χ σj T₁) : ℝ)) *
            (x * x ^ (-(j : ℝ) * η₁)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (C_ZDE * D_rep * M₁ ^ (c_ZDE * (1 - σj))) * (x * x ^ (-(j : ℝ) * η₁)) :=
          mul_le_mul_of_nonneg_right (hZD_bound σj hσj_lo hσj_lt1) (by positivity)
      _ ≤ (C_ZDE * D_rep * M₁ ^ (2 * c_ZDE * (j : ℝ) * η₁)) * (x * x ^ (-(j : ℝ) * η₁)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hM_pow (mul_nonneg hC_ZDE.le hD_rep_nn)) (by positivity)
      _ = C_ZDE * D_rep * x * (M₁ ^ (2 * c_ZDE * (j : ℝ) * η₁) * x ^ (-(j : ℝ) * η₁)) := by ring
      _ = C_ZDE * D_rep * x * r ^ j := by rw [hrj]
  have hgeom : ∑ j ∈ Finset.Icc 1 K, r ^ j ≤ 2 * r := by
    have hsub : Finset.Icc 1 K ⊆ (Finset.range (K + 1)).erase 0 := by
      intro j hj; simp only [Finset.mem_Icc] at hj
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have h1 : ∑ j ∈ Finset.Icc 1 K, r ^ j ≤ ∑ j ∈ (Finset.range (K + 1)).erase 0, r ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr_nn _
    have h2 : ∑ j ∈ (Finset.range (K + 1)).erase 0, r ^ j = (∑ j ∈ Finset.range (K + 1), r ^ j) - 1 := by
      have h0 : (0 : ℕ) ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
      have := Finset.add_sum_erase (Finset.range (K + 1)) (fun j ↦ r ^ j) h0
      rw [pow_zero] at this; linarith
    have h3 : ∑ j ∈ Finset.range (K + 1), r ^ j ≤ 1 / (1 - r) := by
      rw [geom_sum_eq (by linarith : r ≠ 1)]
      have hnum : r ^ (K + 1) - 1 ≥ -1 := by linarith [pow_nonneg hr_nn (K + 1)]
      have hneg : 1 - r ^ (K + 1) ≤ 1 := by linarith [pow_nonneg hr_nn (K + 1)]
      rw [show (r ^ (K + 1) - 1) / (r - 1) = (1 - r ^ (K + 1)) / (1 - r) by
        rw [← neg_div_neg_eq]; congr 1 <;> ring]
      exact div_le_div_of_nonneg_right hneg (by linarith)
    have h4 : 1 / (1 - r) - 1 ≤ 2 * r := by
      have : 1 / (1 - r) - 1 = r / (1 - r) := by field_simp [show 1 - r ≠ 0 by linarith]; ring
      rw [this, div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hcr : C_ZDE * (2 * r) ≤ 1 / 50 := by
    have h1 := mul_le_mul_of_nonneg_left hr_le (by positivity : (0 : ℝ) ≤ 2 * C_ZDE)
    have h2 : 2 * C_ZDE * (1 / (100 * C_ZDE + 100)) ≤ 1 / 50 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  calc ∑ j ∈ Finset.Icc 1 K, _
      ≤ ∑ j ∈ Finset.Icc 1 K, C_ZDE * D_rep * x * r ^ j := Finset.sum_le_sum hslice_le
    _ = C_ZDE * D_rep * x * ∑ j ∈ Finset.Icc 1 K, r ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ C_ZDE * D_rep * x * (2 * r) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (C_ZDE * (2 * r)) * (D_rep * x) := by ring
    _ ≤ (1 / 50 : ℝ) * (D_rep * x) :=
        mul_le_mul_of_nonneg_right hcr (mul_nonneg hD_rep_nn (by linarith))
    _ = (1 / 50 : ℝ) * D_rep * x := by ring

open Classical in
/-- Combined `tsum` bound over ALL non-exceptional zeros in `criticalStrip` across all `χ mod d`. -/
private lemma total_nonexc_zero_sum_le {d : ℕ} (hd : d ≠ 0) (hd2 : 2 ≤ d)
    {c_ZFR C_LO δ₀ C_ZDE c_ZDE x Δ T₁ D_rep : ℝ}
    (hc_ZFR : 0 < c_ZFR) (hCLO : 0 < C_LO) (hδ₀ : 0 < δ₀) (hδ₀_lt : δ₀ < 1 / 2)
    (hC_ZDE : 0 < C_ZDE) (hc_ZDE : 1 ≤ c_ZDE) (hx : 1 < x) (hΔ : 2 ≤ Δ) (hT₁ : 4 ≤ T₁)
    (hM_le_x : (d : ℝ) * T₁ ≤ x) (hD_rep_nn : 0 ≤ D_rep)
    (hr_small : ((((d : ℝ) * T₁) ^ (2 * c_ZDE) / x) ^
      (c_ZFR / Real.log ((d : ℝ) * (T₁ + 3)))) ≤ 1 / (100 * C_ZDE + 100))
    (hband : ∀ (χ : RayClassCharacter (ratModulus d hd)) (t : ℝ),
      (rayClassBandZeroCount χ t 1 : ℝ) ≤
        C_LO * (Real.log ((NumberField.discr ℚ).natAbs * Ideal.absNorm
            (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) +
          (Module.finrank ℚ ℚ : ℝ) * Real.log (|t| + 3)))
    (exc : Option (RayClassCharacter (ratModulus d hd) × ℝ))
    (hExc_zfr : ∀ (χ : RayClassCharacter (ratModulus d hd)) (ρ : ℂ),
      ρ ∈ criticalStrip → rayClassHeckeL χ ρ = 0 → exc ≠ some (χ, ρ.re) ∨ ρ.im ≠ 0 →
        c_ZFR / Real.log ((d : ℝ) * (|ρ.im| + 3)) ≤ 1 - ρ.re)
    (hZD_bound : ∀ σ : ℝ, 1 - δ₀ ≤ σ → σ < 1 →
      (∑ χ : RayClassCharacter (ratModulus d hd),
        TauCeti.zeroCount (rayClassHeckeL χ) Set.univ (excZeroBox hd exc χ σ T₁) : ℝ) ≤
      C_ZDE * D_rep * ((d : ℝ) * T₁) ^ (c_ZDE * (1 - σ)))
    (hsumm : ∀ χ : RayClassCharacter (ratModulus d hd),
      Summable (criticalStrip.indicator fun ρ : ℂ ↦
        (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
          bilatLaplace (narrowWeight (1 / (2 * Δ * Real.log x))) (-ρ * (Real.log x : ℂ)))) :
    let h : ℝ := 1 / (2 * Δ * Real.log x)
    ∑ χ : RayClassCharacter (ratModulus d hd),
      ∑' ρ : ℂ, criticalStrip.indicator (fun ρ : ℂ ↦
        if exc = some (χ, ρ.re) ∧ ρ.im = 0 then (0 : ℝ)
        else (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
          ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖) ρ ≤
      16 * C_LO * (d : ℝ) * (Real.log (d : ℝ) + 1) * (16 * Δ) ^ 4 * x / T₁ ^ 2 +
      4 * C_LO * (d : ℝ) * T₁ * (Real.log (d : ℝ) + Real.log (T₁ + 3)) * x ^ (1 - δ₀) +
      (1 / 50 : ℝ) * D_rep * x := by
  classical
  intro h
  let g (χ : RayClassCharacter (ratModulus d hd)) (ρ : ℂ) : ℝ :=
    criticalStrip.indicator (fun ρ : ℂ ↦
      if exc = some (χ, ρ.re) ∧ ρ.im = 0 then (0 : ℝ)
      else (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
        ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖) ρ
  have hg_nn (χ : RayClassCharacter (ratModulus d hd)) (ρ : ℂ) : 0 ≤ g χ ρ := by
    dsimp only [g]; by_cases hcs : ρ ∈ criticalStrip
    · rw [Set.indicator_of_mem hcs]; split_ifs <;> positivity
    · rw [Set.indicator_of_notMem hcs]
  have hg_summ (χ : RayClassCharacter (ratModulus d hd)) : Summable (g χ) := by
    have hnorm_s : Summable (fun ρ : ℂ ↦ ‖criticalStrip.indicator (fun ρ : ℂ ↦
        (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
          bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))) ρ‖) :=
      (hsumm χ).norm
    refine Summable.of_nonneg_of_le (hg_nn χ) (fun ρ ↦ ?_) hnorm_s
    dsimp only [g]
    by_cases hcs : ρ ∈ criticalStrip
    · rw [Set.indicator_of_mem hcs, Set.indicator_of_mem hcs, norm_mul, Complex.norm_natCast]
      split_ifs
      · positivity
      · exact le_rfl
    · simp [hcs]
  rw [← Summable.tsum_finsetSum (fun χ _ ↦ hg_summ χ)]
  refine Real.tsum_le_of_sum_le
    (fun ρ ↦ Finset.sum_nonneg fun χ _ ↦ hg_nn χ ρ) fun S ↦ ?_
  rw [Finset.sum_comm]
  set S_cs := S.filter (fun ρ ↦ ρ ∈ criticalStrip)
  have hS_cs (χ : RayClassCharacter (ratModulus d hd)) :
      ∑ ρ ∈ S, g χ ρ = ∑ ρ ∈ S_cs,
        (if exc = some (χ, ρ.re) ∧ ρ.im = 0 then (0 : ℝ)
          else (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
            ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    dsimp only [g]; by_cases hcs : ρ ∈ criticalStrip <;> simp [hcs]
  simp_rw [hS_cs]
  set S_A := S_cs.filter (fun ρ ↦ T₁ < |ρ.im|)
  set S_rest := S_cs.filter (fun ρ ↦ ¬ T₁ < |ρ.im|)
  set S_B := S_rest.filter (fun ρ ↦ ρ.re < 1 - δ₀)
  set S_C := S_rest.filter (fun ρ ↦ ¬ ρ.re < 1 - δ₀)
  have hpart (χ : RayClassCharacter (ratModulus d hd)) :
      ∑ ρ ∈ S_cs, (if exc = some (χ, ρ.re) ∧ ρ.im = 0 then (0 : ℝ)
        else (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
          ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖) ≤
      (∑ ρ ∈ S_A, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
          ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖) +
      (∑ ρ ∈ S_B, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
          ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖) +
      (∑ ρ ∈ S_C, (if exc = some (χ, ρ.re) ∧ ρ.im = 0 then (0 : ℝ)
        else (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
          ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖)) := by
    rw [← Finset.sum_filter_add_sum_filter_not S_cs (fun ρ ↦ T₁ < |ρ.im|),
      ← Finset.sum_filter_add_sum_filter_not S_rest (fun ρ ↦ ρ.re < 1 - δ₀), ← add_assoc]
    have hA : ∑ ρ ∈ S_A, (if exc = some (χ, ρ.re) ∧ ρ.im = 0 then (0 : ℝ)
          else (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
            ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖) ≤
        ∑ ρ ∈ S_A, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
          ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖ :=
      Finset.sum_le_sum fun ρ _ ↦ by split_ifs <;> [positivity; exact le_rfl]
    have hB : ∑ ρ ∈ S_B, (if exc = some (χ, ρ.re) ∧ ρ.im = 0 then (0 : ℝ)
          else (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
            ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖) ≤
        ∑ ρ ∈ S_B, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
          ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖ :=
      Finset.sum_le_sum fun ρ _ ↦ by split_ifs <;> [positivity; exact le_rfl]
    linarith
  have hsum_part := (Finset.sum_le_sum (s := Finset.univ) fun χ _ ↦ hpart χ).trans_eq <| by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hA_bd := zero_sum_regionA_le hd hd2 hCLO hx hΔ hT₁ hband S_A fun ρ hρ ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hρ
    exact ⟨(Finset.mem_filter.mp h1).2, h2⟩
  have hB_bd := zero_sum_regionB_le hd hd2 hCLO hδ₀ hx hΔ hT₁ hband S_B fun ρ hρ ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hρ
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨(Finset.mem_filter.mp h3).2, not_lt.mp h4, h2⟩
  have hC_bd := zero_sum_regionC_le hd hd2 hc_ZFR hδ₀ hδ₀_lt hC_ZDE hc_ZDE hx hΔ hT₁
    hM_le_x hD_rep_nn hr_small exc hExc_zfr hZD_bound S_C fun ρ hρ ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hρ
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨(Finset.mem_filter.mp h3).2, not_lt.mp h4, not_lt.mp h2⟩
  linarith

/-! ### Proof of Theorem 2 over `ℚ` -/

open Classical in
/-- Helper: extract the single optional exceptional zero from the complex `tsum` over `criticalStrip`. -/
private lemma main_sub_exc_re_ge {d : ℕ} (hd : d ≠ 0) {h x Δ : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1 / 2) (hx : 1 < x) (hΔ : 2 ≤ Δ)
    (hh_eq : h = 1 / (2 * Δ * Real.log x))
    (c_a : RayClassGroup (ratModulus d hd))
    (exc : Option (RayClassCharacter (ratModulus d hd) × ℝ))
    (hExc_prop : ∀ χ₁ β₁, exc = some (χ₁, β₁) →
      IsRealGaloisChar χ₁ ∧ 0 < β₁ ∧ β₁ < 1 ∧
      rayClassHeckeL χ₁ (β₁ : ℂ) = 0 ∧ deriv (rayClassHeckeL χ₁) (β₁ : ℂ) ≠ 0)
    (hsumm : ∀ χ : RayClassCharacter (ratModulus d hd),
      Summable (criticalStrip.indicator fun ρ : ℂ ↦
        (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
          bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ)))) :
    (1 / 8 : ℝ) * repFactor x exc * x -
      ∑ χ : RayClassCharacter (ratModulus d hd),
        ∑' ρ : ℂ, criticalStrip.indicator (fun ρ : ℂ ↦
          if exc = some (χ, ρ.re) ∧ ρ.im = 0 then (0 : ℝ)
          else (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
            ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖) ρ ≤
      (∑ χ : RayClassCharacter (ratModulus d hd),
        (((χ c_a)⁻¹ : ℂˣ) : ℂ) *
          (Set.indicator ({1} : Set (RayClassCharacter (ratModulus d hd)))
            (fun _ ↦ bilatLaplace (narrowWeight h) (-(Real.log x : ℂ))) χ -
          ∑' ρ : ℂ, criticalStrip.indicator (fun ρ : ℂ ↦
            (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
              bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))) ρ)).re := by
  classical
  have hF1_ge : x / 2 ≤ (bilatLaplace (narrowWeight h) (-(Real.log x : ℂ))).re := by
    rw [hh_eq]; exact (bilatLaplace_narrowWeight_one_bounds hx hΔ).1
  have hsum_ind : (∑ χ : RayClassCharacter (ratModulus d hd),
      (((χ c_a)⁻¹ : ℂˣ) : ℂ) *
        Set.indicator ({1} : Set (RayClassCharacter (ratModulus d hd)))
          (fun _ ↦ bilatLaplace (narrowWeight h) (-(Real.log x : ℂ))) χ) =
      bilatLaplace (narrowWeight h) (-(Real.log x : ℂ)) := by
    rw [Finset.sum_eq_single (1 : RayClassCharacter (ratModulus d hd))]
    · simp
    · intro χ _ hne; simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)]
    · intro h1; exact absurd (Finset.mem_univ _) h1
  have hsplit_sum :
      ∑ χ : RayClassCharacter (ratModulus d hd),
        (((χ c_a)⁻¹ : ℂˣ) : ℂ) *
          (Set.indicator ({1} : Set (RayClassCharacter (ratModulus d hd)))
            (fun _ ↦ bilatLaplace (narrowWeight h) (-(Real.log x : ℂ))) χ -
          ∑' ρ : ℂ, criticalStrip.indicator (fun ρ : ℂ ↦
            (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
              bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))) ρ) =
      bilatLaplace (narrowWeight h) (-(Real.log x : ℂ)) -
      ∑ χ : RayClassCharacter (ratModulus d hd), (((χ c_a)⁻¹ : ℂˣ) : ℂ) *
        ∑' ρ : ℂ, criticalStrip.indicator (fun ρ : ℂ ↦
          (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
            bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))) ρ := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hsum_ind]
  rw [hsplit_sum, Complex.sub_re]
  cases hexc : exc with
  | none =>
    simp only [repFactor, mul_one]
    have hzero_le :
        (∑ χ : RayClassCharacter (ratModulus d hd), (((χ c_a)⁻¹ : ℂˣ) : ℂ) *
          ∑' ρ : ℂ, criticalStrip.indicator (fun ρ : ℂ ↦
            (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
              bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))) ρ).re ≤
        ∑ χ : RayClassCharacter (ratModulus d hd),
          ∑' ρ : ℂ, criticalStrip.indicator (fun ρ : ℂ ↦
            (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
              ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖) ρ := by
      calc _ ≤ ‖∑ χ : RayClassCharacter (ratModulus d hd), _‖ := Complex.re_le_norm _
        _ ≤ ∑ χ : RayClassCharacter (ratModulus d hd),
              ‖(((χ c_a)⁻¹ : ℂˣ) : ℂ) * ∑' ρ : ℂ, _‖ := norm_sum_le _ _
        _ ≤ ∑ χ : RayClassCharacter (ratModulus d hd),
              ∑' ρ : ℂ, ‖criticalStrip.indicator (fun ρ : ℂ ↦
                (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
                  bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))) ρ‖ :=
            Finset.sum_le_sum fun χ _ ↦ by
              rw [norm_mul, norm_character_inv_apply, one_mul]
              exact norm_tsum_le_tsum_norm (hsumm χ).norm
        _ = _ := Finset.sum_congr rfl fun χ _ ↦ tsum_congr fun ρ ↦ by
              by_cases hcs : ρ ∈ criticalStrip
              · simp [hcs]
              · simp [hcs]
    simp only [reduceCtorEq, false_and, ↓reduceIte]
    linarith
  | some p =>
    rcases p with ⟨χ₁, β₁⟩
    obtain ⟨hreal, hβ0, hβ1, hzero₁, hderiv₁⟩ := hExc_prop χ₁ β₁ hexc
    have hord₁ : analyticOrderNatAt (rayClassHeckeL χ₁) (β₁ : ℂ) = 1 :=
      analyticOrderNatAt_rayClassHeckeL_eq_one_of_simple χ₁ hβ1 hzero₁ hderiv₁
    have hβ_cs : (β₁ : ℂ) ∈ criticalStrip :=
      (mem_criticalStrip_iff _).mpr ⟨by simpa using hβ0, by simpa using hβ1⟩
    let fχ (χ : RayClassCharacter (ratModulus d hd)) (ρ : ℂ) : ℂ :=
      criticalStrip.indicator (fun ρ : ℂ ↦
        (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
          bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))) ρ
    let fχ_exc (χ : RayClassCharacter (ratModulus d hd)) (ρ : ℂ) : ℂ :=
      if χ = χ₁ ∧ ρ = (β₁ : ℂ) then 0 else fχ χ ρ
    have htsum_split (χ : RayClassCharacter (ratModulus d hd)) :
        (∑' ρ : ℂ, fχ χ ρ) =
        (if χ = χ₁ then bilatLaplace (narrowWeight h) (-(β₁ : ℂ) * (Real.log x : ℂ)) else 0) +
          ∑' ρ : ℂ, fχ_exc χ ρ := by
      by_cases hχ : χ = χ₁
      · subst hχ
        have hdiff : ∀ ρ : ℂ, fχ χ ρ =
            (if ρ = (β₁ : ℂ) then bilatLaplace (narrowWeight h) (-(β₁ : ℂ) * (Real.log x : ℂ))
              else 0) + fχ_exc χ ρ := fun ρ ↦ by
          by_cases hρ : ρ = (β₁ : ℂ)
          · subst hρ; simp [fχ, fχ_exc, hβ_cs, hord₁]
          · simp [fχ_exc, hρ]
        have hs1 : Summable (fun ρ : ℂ ↦
            if ρ = (β₁ : ℂ) then bilatLaplace (narrowWeight h) (-(β₁ : ℂ) * (Real.log x : ℂ))
            else 0) := (hasSum_ite_eq (β₁ : ℂ) _).summable
        have hs2 : Summable (fχ_exc χ) := by
          have : fχ_exc χ = fun ρ ↦ fχ χ ρ -
              (if ρ = (β₁ : ℂ) then bilatLaplace (narrowWeight h) (-(β₁ : ℂ) * (Real.log x : ℂ))
                else 0) := funext fun ρ ↦ by
            have := hdiff ρ; linear_combination -this
          rw [this]; exact (hsumm χ).sub hs1
        rw [tsum_congr hdiff, hs1.tsum_add hs2, tsum_ite_eq]
        simp only [↓reduceIte]
      · simp [hχ, fχ_exc]
    have hsum_exc_split :
        (∑ χ : RayClassCharacter (ratModulus d hd), (((χ c_a)⁻¹ : ℂˣ) : ℂ) * ∑' ρ : ℂ, fχ χ ρ) =
        (((χ₁ c_a)⁻¹ : ℂˣ) : ℂ) * bilatLaplace (narrowWeight h) (-(β₁ : ℂ) * (Real.log x : ℂ)) +
        ∑ χ : RayClassCharacter (ratModulus d hd),
          (((χ c_a)⁻¹ : ℂˣ) : ℂ) * ∑' ρ : ℂ, fχ_exc χ ρ := by
      simp_rw [htsum_split, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single χ₁]
      · simp
      · intro χ _ hne; simp [hne]
      · intro h1; exact absurd (Finset.mem_univ _) h1
    have hchi1_real : (((χ₁ c_a)⁻¹ : ℂˣ) : ℂ).im = 0 ∧ (((χ₁ c_a)⁻¹ : ℂˣ) : ℂ).re ≤ 1 := by
      have hsq : ((((χ₁ c_a)⁻¹ : ℂˣ) : ℂ)) ^ 2 = 1 := by
        rw [← Units.val_pow_eq_pow_val, inv_pow, ← MonoidHom.pow_apply,
          (isRealGaloisChar_iff χ₁).mp hreal, MonoidHom.one_apply, inv_one, Units.val_one]
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    have hre_prod :
        ((((χ₁ c_a)⁻¹ : ℂˣ) : ℂ) *
          bilatLaplace (narrowWeight h) (-(β₁ : ℂ) * (Real.log x : ℂ))).re =
        (((χ₁ c_a)⁻¹ : ℂˣ) : ℂ).re *
          (bilatLaplace (narrowWeight h) (-(β₁ : ℂ) * (Real.log x : ℂ))).re := by
      rw [Complex.mul_re, hchi1_real.1, zero_mul, sub_zero]
    have hmain_ge : (1 / 8 : ℝ) * repFactor x (some (χ₁, β₁)) * x ≤
        (bilatLaplace (narrowWeight h) (-(Real.log x : ℂ))).re -
          ((((χ₁ c_a)⁻¹ : ℂˣ) : ℂ) *
            bilatLaplace (narrowWeight h) (-(β₁ : ℂ) * (Real.log x : ℂ))).re := by
      rw [hre_prod]
      dsimp only [repFactor]
      have h1 := bilatLaplace_narrowWeight_sub_siegel_ge hh hh1 hx hβ1 hchi1_real.2
      have hD_nn : 0 ≤ min 1 ((1 - β₁) * Real.log x) :=
        le_min zero_le_one (mul_nonneg (by linarith) (Real.log_pos hx).le)
      have h2 : (1 / 8 : ℝ) * min 1 ((1 - β₁) * Real.log x) * x ≤
          (1 / 4 : ℝ) * min 1 ((1 - β₁) * Real.log x) *
            (bilatLaplace (narrowWeight h) (-(Real.log x : ℂ))).re := by
        have := mul_le_mul_of_nonneg_left hF1_ge (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) hD_nn)
        linarith
      exact h2.trans h1
    have hrest_le :
        (∑ χ : RayClassCharacter (ratModulus d hd),
          (((χ c_a)⁻¹ : ℂˣ) : ℂ) * ∑' ρ : ℂ, fχ_exc χ ρ).re ≤
        ∑ χ : RayClassCharacter (ratModulus d hd),
          ∑' ρ : ℂ, criticalStrip.indicator (fun ρ : ℂ ↦
            if some (χ₁, β₁) = some (χ, ρ.re) ∧ ρ.im = 0 then (0 : ℝ)
            else (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
              ‖bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))‖) ρ := by
      have hs_exc (χ : RayClassCharacter (ratModulus d hd)) : Summable (fun ρ ↦ ‖fχ_exc χ ρ‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ρ ↦ ?_) (hsumm χ).norm
        dsimp only [fχ_exc]; split_ifs
        · simp
        · exact le_rfl
      calc _ ≤ ‖∑ χ : RayClassCharacter (ratModulus d hd), _‖ := Complex.re_le_norm _
        _ ≤ ∑ χ : RayClassCharacter (ratModulus d hd),
              ‖(((χ c_a)⁻¹ : ℂˣ) : ℂ) * ∑' ρ : ℂ, fχ_exc χ ρ‖ := norm_sum_le _ _
        _ ≤ ∑ χ : RayClassCharacter (ratModulus d hd), ∑' ρ : ℂ, ‖fχ_exc χ ρ‖ :=
            Finset.sum_le_sum fun χ _ ↦ by
              rw [norm_mul, norm_character_inv_apply, one_mul]
              exact norm_tsum_le_tsum_norm (hs_exc χ)
        _ = _ := Finset.sum_congr rfl fun χ _ ↦ tsum_congr fun ρ ↦ by
              dsimp only [fχ_exc, fχ]
              have hiff : (χ = χ₁ ∧ ρ = (β₁ : ℂ)) ↔ (some (χ₁, β₁) = some (χ, ρ.re) ∧ ρ.im = 0) := by
                constructor
                · rintro ⟨rfl, rfl⟩; simp
                · rintro ⟨heq, him⟩
                  have hpair := Option.some.inj heq
                  have h1 : χ = χ₁ := (Prod.mk.inj hpair).1.symm
                  have h2 : ρ.re = β₁ := (Prod.mk.inj hpair).2.symm
                  exact ⟨h1, Complex.ext (by simpa using h2) (by simpa using him)⟩
              by_cases hcs : ρ ∈ criticalStrip
              · by_cases hcond : χ = χ₁ ∧ ρ = (β₁ : ℂ)
                · rcases hcond with ⟨rfl, rfl⟩; simp [hcs]
                · simp only [hcond, ↓reduceIte, Set.indicator_of_mem hcs, hiff.not.mp hcond,
                    norm_mul, Complex.norm_natCast]
              · by_cases hcond : χ = χ₁ ∧ ρ = (β₁ : ℂ)
                · rcases hcond with ⟨rfl, rfl⟩; simp [hcs]
                · simp only [hcond, ↓reduceIte, Set.indicator_of_notMem hcs, norm_zero]
    change (1 / 8 : ℝ) * repFactor x (some (χ₁, β₁)) * x - _ ≤ _
    rw [show ∑ χ : RayClassCharacter (ratModulus d hd),
          (((χ c_a)⁻¹ : ℂˣ) : ℂ) * ∑' ρ : ℂ, criticalStrip.indicator (fun ρ : ℂ ↦
            (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
              bilatLaplace (narrowWeight h) (-ρ * (Real.log x : ℂ))) ρ =
        (((χ₁ c_a)⁻¹ : ℂˣ) : ℂ) * bilatLaplace (narrowWeight h) (-(β₁ : ℂ) * (Real.log x : ℂ)) +
        ∑ χ : RayClassCharacter (ratModulus d hd),
          (((χ c_a)⁻¹ : ℂˣ) : ℂ) * ∑' ρ : ℂ, fχ_exc χ ρ from hsum_exc_split, Complex.add_re]
    linarith

/-- Real-arithmetic bounds for Regions A and B in `effective_shortInterval_linnik`. -/
private lemma effective_shortInterval_errAB
    {C_LO δ₀ c_S L Q X Δ T₁ M₁ D_rep : ℝ}
    (hCLO : 0 < C_LO) (hδ₀ : 0 < δ₀) (hc_S : 0 < c_S)
    (hL40 : 40 ≤ L) (hL_δ : 30 / δ₀ ≤ L)
    (hQ1024 : 1024 ≤ Q) (hΔ : 2 ≤ Δ) (hX_ge : (Q * Δ) ^ L ≤ X)
    (hT₁_eq : T₁ = (32 * Q * Δ) ^ 5) (hT₁_ge4 : 4 ≤ T₁)
    (hM₁_eq : M₁ = Q * T₁) (hM₁_le_12 : M₁ ≤ (Q * Δ) ^ 12)
    (hD_rep_ge : c_S / Q ^ 2 ≤ D_rep)
    (hB3_Q : 3200 * C_LO / c_S ≤ Q) :
    16 * C_LO * Q * (Real.log Q + 1) * (16 * Δ) ^ 4 * X / T₁ ^ 2 ≤ (1 / 100 : ℝ) * D_rep * X ∧
    4 * C_LO * Q * T₁ * (Real.log Q + Real.log (T₁ + 3)) * X ^ (1 - δ₀) ≤
      (1 / 100 : ℝ) * D_rep * X := by
  have hQΔ_ge : (2048 : ℝ) ≤ Q * Δ := by nlinarith only [hQ1024, hΔ]
  have hQΔ_pos : (0 : ℝ) < Q * Δ := by linarith
  have hQΔ_pow_le (e : ℝ) (he : e ≤ L) : (Q * Δ) ^ e ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) he).trans hX_ge
  have hXpos : 0 < X := lt_of_lt_of_le (by positivity)
    ((Real.rpow_le_rpow (by positivity) hQΔ_ge (by positivity : (0 : ℝ) ≤ 40)).trans
      (hQΔ_pow_le 40 hL40))
  have hlogQ_le : Real.log Q + 1 ≤ Q := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < Q)]
  constructor
  · have hT₁_sq : (32 * Q * Δ) ^ 10 = T₁ ^ 2 := by rw [hT₁_eq]; ring
    have h1 : 16 * C_LO * Q * (Real.log Q + 1) * (16 * Δ) ^ 4 / T₁ ^ 2 ≤
        (3200 * C_LO / c_S) * (c_S / Q ^ 2) / (100 * Q ^ 6) := by
      rw [← hT₁_sq]
      have hnum : 16 * C_LO * Q * (Real.log Q + 1) * (16 * Δ) ^ 4 ≤
          16 * C_LO * Q ^ 2 * (16 * Δ) ^ 4 := by
        have := mul_le_mul_of_nonneg_left hlogQ_le (by positivity : 0 ≤ 16 * C_LO * Q)
        have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (16 * Δ) ^ 4)
        linarith
      have hden : (32 * Q * Δ) ^ 10 ≥ (16 * Δ) ^ 4 * Q ^ 10 := by
        have h16 : (32 * Q * Δ) ^ 10 = 32 ^ 10 * Q ^ 10 * Δ ^ 10 := by ring
        have hΔ4 : Δ ^ 4 ≤ Δ ^ 10 := pow_le_pow_right₀ (by linarith) (by decide)
        rw [h16]
        have : (16 * Δ) ^ 4 = 16 ^ 4 * Δ ^ 4 := by ring
        rw [this]; nlinarith only [hΔ4, pow_nonneg (show 0 ≤ Q by linarith) 10, pow_nonneg (show 0 ≤ Δ by linarith) 4]
      have hstep : 16 * C_LO * Q ^ 2 * (16 * Δ) ^ 4 / (32 * Q * Δ) ^ 10 ≤
          16 * C_LO / Q ^ 8 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 16 * C_LO)
        linarith
      have hrhs : (3200 * C_LO / c_S) * (c_S / Q ^ 2) / (100 * Q ^ 6) =
          32 * C_LO / Q ^ 8 := by field_simp [hc_S.ne', show Q ≠ 0 by linarith]; ring
      rw [hrhs]
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
        (hstep.trans (div_le_div_of_nonneg_right (by linarith) (by positivity)))
    have hB3 : 3200 * C_LO / c_S ≤ Q ^ 6 :=
      hB3_Q.trans (le_self_pow₀ (by linarith) (by decide))
    have h2 : (3200 * C_LO / c_S) * (c_S / Q ^ 2) / (100 * Q ^ 6) ≤ (1 / 100 : ℝ) * D_rep := by
      calc _ ≤ Q ^ 6 * D_rep / (100 * Q ^ 6) :=
            div_le_div_of_nonneg_right
              (mul_le_mul hB3 hD_rep_ge (by positivity) (by positivity)) (by positivity)
        _ = (1 / 100 : ℝ) * D_rep := by field_simp [show Q ≠ 0 by linarith]
    have hmul := mul_le_mul_of_nonneg_right (h1.trans h2) hXpos.le
    calc 16 * C_LO * Q * (Real.log Q + 1) * (16 * Δ) ^ 4 * X / T₁ ^ 2
        = 16 * C_LO * Q * (Real.log Q + 1) * (16 * Δ) ^ 4 / T₁ ^ 2 * X := by ring
      _ ≤ (1 / 100 : ℝ) * D_rep * X := hmul
  · have hX_split : X ^ (1 - δ₀) = X * X ^ (-δ₀) := by
      rw [show 1 - δ₀ = 1 + (-δ₀) by ring, Real.rpow_add hXpos, Real.rpow_one]
    rw [hX_split]
    have hX_neg : X ^ (-δ₀) ≤ (Q * Δ) ^ (-30 : ℝ) := by
      have h1 : (Q * Δ) ^ (30 : ℝ) ≤ X ^ δ₀ := by
        have h2 : (Q * Δ) ^ (30 / δ₀) ≤ X := hQΔ_pow_le (30 / δ₀) hL_δ
        have h3 := Real.rpow_le_rpow (by positivity) h2 hδ₀.le
        rwa [← Real.rpow_mul hQΔ_pos.le, div_mul_cancel₀ _ hδ₀.ne'] at h3
      rw [Real.rpow_neg hXpos.le, Real.rpow_neg hQΔ_pos.le]
      exact inv_anti₀ (by positivity) h1
    have hlog_sum : Real.log Q + Real.log (T₁ + 3) ≤ 2 * Q * T₁ := by
      have h1 : Real.log Q ≤ Q := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < Q)]
      have h2 : Real.log (T₁ + 3) ≤ T₁ + 2 := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < T₁ + 3)]
      nlinarith only [hQ1024, hT₁_ge4, h1, h2]
    have hfac : 4 * C_LO * Q * T₁ * (Real.log Q + Real.log (T₁ + 3)) ≤ 8 * C_LO * M₁ ^ 2 := by
      rw [hM₁_eq]
      have := mul_le_mul_of_nonneg_left hlog_sum (by positivity : 0 ≤ 4 * C_LO * Q * T₁)
      linarith
    have hM2_le : M₁ ^ 2 ≤ (Q * Δ) ^ (24 : ℝ) := by
      have hM₁_nn : 0 ≤ M₁ := by rw [hM₁_eq]; positivity
      have h1 : M₁ ^ 2 ≤ ((Q * Δ) ^ 12) ^ 2 := pow_le_pow_left₀ hM₁_nn hM₁_le_12 2
      rw [show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith [show ((Q * Δ) ^ 12) ^ 2 = (Q * Δ) ^ 24 by ring]
    have hcomb : M₁ ^ 2 * X ^ (-δ₀) ≤ (Q * Δ) ^ (-6 : ℝ) := by
      calc M₁ ^ 2 * X ^ (-δ₀)
          ≤ (Q * Δ) ^ (24 : ℝ) * (Q * Δ) ^ (-30 : ℝ) :=
            mul_le_mul hM2_le hX_neg (by positivity) (by positivity)
        _ = (Q * Δ) ^ (-6 : ℝ) := by rw [← Real.rpow_add hQΔ_pos]; norm_num
    have hQ6 : (Q * Δ) ^ (-6 : ℝ) ≤ (Q ^ 6)⁻¹ := by
      rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hQΔ_pos.le, Real.rpow_natCast]
      exact inv_anti₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by linarith) (by linarith)) 6)
    have hB3 : 3200 * C_LO / c_S ≤ Q ^ 4 :=
      hB3_Q.trans (le_self_pow₀ (by linarith) (by decide))
    have h8_le : 8 * C_LO * (Q ^ 6)⁻¹ ≤ (1 / 100 : ℝ) * D_rep := by
      have h1 : 8 * C_LO * (Q ^ 6)⁻¹ ≤ (3200 * C_LO / c_S) * (c_S / Q ^ 2) / (100 * Q ^ 4) := by
        rw [show (3200 * C_LO / c_S) * (c_S / Q ^ 2) / (100 * Q ^ 4) =
          32 * C_LO * (Q ^ 6)⁻¹ by field_simp [hc_S.ne', show Q ≠ 0 by linarith]; ring]
        have : 0 ≤ C_LO * (Q ^ 6)⁻¹ := by positivity
        linarith
      have h2 : (3200 * C_LO / c_S) * (c_S / Q ^ 2) / (100 * Q ^ 4) ≤ (1 / 100 : ℝ) * D_rep := by
        calc _ ≤ Q ^ 4 * D_rep / (100 * Q ^ 4) :=
              div_le_div_of_nonneg_right
                (mul_le_mul hB3 hD_rep_ge (by positivity) (by positivity)) (by positivity)
          _ = (1 / 100 : ℝ) * D_rep := by field_simp [show Q ≠ 0 by linarith]
      exact h1.trans h2
    calc 4 * C_LO * Q * T₁ * (Real.log Q + Real.log (T₁ + 3)) * (X * X ^ (-δ₀))
        = (4 * C_LO * Q * T₁ * (Real.log Q + Real.log (T₁ + 3)) * X ^ (-δ₀)) * X := by ring
      _ ≤ (8 * C_LO * (M₁ ^ 2 * X ^ (-δ₀))) * X := by
            refine mul_le_mul_of_nonneg_right ?_ hXpos.le
            have := mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg hXpos.le (-δ₀))
            linarith
      _ ≤ (8 * C_LO * (Q ^ 6)⁻¹) * X :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcomb.trans hQ6) (by positivity)) hXpos.le
      _ ≤ ((1 / 100 : ℝ) * D_rep) * X := mul_le_mul_of_nonneg_right h8_le hXpos.le
      _ = (1 / 100 : ℝ) * D_rep * X := by ring

/-- Real-arithmetic contraction check `r_small` for Region C. -/
private lemma effective_shortInterval_r_small
    {c_ZFR C_ZDE c_ZDE A_zde L Q X Δ T₁ M₁ : ℝ}
    (hc_ZFR : 0 < c_ZFR) (hC_ZDE : 0 < C_ZDE) (hc_ZDE : 1 ≤ c_ZDE)
    (hA_def : A_zde = 2 * Real.log (100 * C_ZDE + 100) / c_ZFR + 1)
    (hA_pos : 0 < A_zde) (hL_zde : 12 * (2 * c_ZDE + A_zde) + 20 ≤ L)
    (hQ1024 : 1024 ≤ Q) (hΔ : 2 ≤ Δ) (hX_ge : (Q * Δ) ^ L ≤ X)
    (hT₁_ge4 : 4 ≤ T₁) (hM₁_eq : M₁ = Q * T₁) (hM₁_le_12 : M₁ ≤ (Q * Δ) ^ 12) :
    (M₁ ^ (2 * c_ZDE) / X) ^ (c_ZFR / Real.log (Q * (T₁ + 3))) ≤ 1 / (100 * C_ZDE + 100) := by
  have hQΔ_ge : (2048 : ℝ) ≤ Q * Δ := by nlinarith only [hQ1024, hΔ]
  have hQΔ_pos : (0 : ℝ) < Q * Δ := by linarith
  have hM₁_ge8 : 8 ≤ M₁ := by rw [hM₁_eq]; nlinarith only [hQ1024, hT₁_ge4]
  have hXpos : 0 < X := lt_of_lt_of_le (by positivity) hX_ge
  have hlogM_pos : 0 < Real.log M₁ := Real.log_pos (by linarith)
  have hT3 : Q * (T₁ + 3) ≤ M₁ ^ 2 := by
    have hQT : 4096 ≤ Q * T₁ := by nlinarith only [hQ1024, hT₁_ge4]
    rw [hM₁_eq]; nlinarith only [hQ1024, hT₁_ge4, hQT]
  have hlog_cmp : Real.log (Q * (T₁ + 3)) ≤ 2 * Real.log M₁ := by
    have h1 := Real.log_le_log (by positivity) hT3
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hlog_pos3 : 0 < Real.log (Q * (T₁ + 3)) :=
    Real.log_pos (by nlinarith only [hQ1024, hT₁_ge4])
  have hη_ge : c_ZFR / (2 * Real.log M₁) ≤ c_ZFR / Real.log (Q * (T₁ + 3)) :=
    div_le_div_of_nonneg_left hc_ZFR.le hlog_pos3 hlog_cmp
  have hX_ge_M : M₁ ^ (2 * c_ZDE + A_zde) ≤ X := by
    have h1 : M₁ ^ (2 * c_ZDE + A_zde) ≤ ((Q * Δ) ^ (12 : ℝ)) ^ (2 * c_ZDE + A_zde) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      simpa [Real.rpow_natCast] using hM₁_le_12
    rw [← Real.rpow_mul hQΔ_pos.le] at h1
    exact h1.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hX_ge)
  have hbase_le : M₁ ^ (2 * c_ZDE) / X ≤ M₁ ^ (-A_zde) := by
    rw [div_le_iff₀ hXpos, Real.rpow_neg (by positivity), inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    calc M₁ ^ (2 * c_ZDE) * M₁ ^ A_zde = M₁ ^ (2 * c_ZDE + A_zde) :=
          (Real.rpow_add (by positivity) _ _).symm
      _ ≤ X := hX_ge_M
  have hpow1 : (M₁ ^ (2 * c_ZDE) / X) ^ (c_ZFR / Real.log (Q * (T₁ + 3))) ≤
      (M₁ ^ (-A_zde)) ^ (c_ZFR / Real.log (Q * (T₁ + 3))) :=
    Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
  have hpow2 : (M₁ ^ (-A_zde)) ^ (c_ZFR / Real.log (Q * (T₁ + 3))) ≤
      (M₁ ^ (-A_zde)) ^ (c_ZFR / (2 * Real.log M₁)) := by
    have hle1 : M₁ ^ (-A_zde) ≤ 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hA_pos.le)
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hle1 hη_ge
  have heval : (M₁ ^ (-A_zde)) ^ (c_ZFR / (2 * Real.log M₁)) = Real.exp (-A_zde * c_ZFR / 2) := by
    rw [← Real.rpow_mul (by positivity), Real.rpow_def_of_pos (by positivity)]
    congr 1; field_simp [hlogM_pos.ne']
  have hexp_le : Real.exp (-A_zde * c_ZFR / 2) ≤ 1 / (100 * C_ZDE + 100) := by
    have harg : -A_zde * c_ZFR / 2 ≤ -Real.log (100 * C_ZDE + 100) := by
      rw [hA_def]; field_simp [hc_ZFR.ne']; linarith
    calc Real.exp (-A_zde * c_ZFR / 2) ≤ Real.exp (-Real.log (100 * C_ZDE + 100)) :=
          Real.exp_le_exp.mpr harg
      _ = 1 / (100 * C_ZDE + 100) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
  exact (hpow1.trans hpow2).trans (heval.symm ▸ hexp_le)

/-- Pure real-arithmetic error-term assembly extracted from `effective_shortInterval_linnik`
to keep elaboration fast and heartbeat usage small. -/
private lemma effective_shortInterval_error_assembly
    {C_LO δ₀ c_S L Q X Δ T₁ M₁ D_rep P_card : ℝ}
    (hCLO : 0 < C_LO) (hδ₀ : 0 < δ₀) (hc_S : 0 < c_S)
    (hL40 : 40 ≤ L) (hL_δ : 30 / δ₀ ≤ L)
    (hQ1024 : 1024 ≤ Q) (hΔ : 2 ≤ Δ) (hX_ge : (Q * Δ) ^ L ≤ X)
    (hT₁_eq : T₁ = (32 * Q * Δ) ^ 5) (hT₁_ge4 : 4 ≤ T₁)
    (hM₁_eq : M₁ = Q * T₁) (hM₁_le_12 : M₁ ≤ (Q * Δ) ^ 12)
    (hD_rep_ge : c_S / Q ^ 2 ≤ D_rep)
    (hB3_Q : 3200 * C_LO / c_S ≤ Q)
    (hB4_Q : 3 * 96 ^ 4 * C_LO * 100 / c_S ≤ Q)
    (hB5_Q : 100 / c_S ≤ Q)
    (hB6_Q : 500000 / c_S ≤ Q)
    (hmaster :
      (1 / 8 : ℝ) * D_rep * X -
        (16 * C_LO * Q * (Real.log Q + 1) * (16 * Δ) ^ 4 * X / T₁ ^ 2 +
         4 * C_LO * Q * T₁ * (Real.log Q + Real.log (T₁ + 3)) * X ^ (1 - δ₀) +
         (1 / 50 : ℝ) * D_rep * X) -
        Q -
        3 * C_LO * Q * Real.log Q * (96 * Δ) ^ 4 * X ^ (-(1 / 2 : ℝ)) ≤
      P_card * (8 * Q * Δ * Real.log X) +
        16 * Q * Δ * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2) :
    X ^ (1 / 2 : ℝ) ≤ P_card := by
  obtain ⟨herr_A, herr_B⟩ := effective_shortInterval_errAB hCLO hδ₀ hc_S hL40 hL_δ
    hQ1024 hΔ hX_ge hT₁_eq hT₁_ge4 hM₁_eq hM₁_le_12 hD_rep_ge hB3_Q
  have hQΔ_ge : (2048 : ℝ) ≤ Q * Δ := by nlinarith only [hQ1024, hΔ]
  have hQΔ_pos : (0 : ℝ) < Q * Δ := by linarith
  have hQΔ_pow_le (e : ℝ) (he : e ≤ L) : (Q * Δ) ^ e ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) he).trans hX_ge
  have hX_gt4 : 4 ≤ X := by
    have h1 : (2048 : ℝ) ^ (40 : ℝ) ≤ (Q * Δ) ^ L :=
      (Real.rpow_le_rpow (by positivity) hQΔ_ge (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hL40)
    have h2 : (4 : ℝ) ≤ (2048 : ℝ) ^ (40 : ℝ) := by
      rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact (by norm_num : (4 : ℝ) ≤ 2048).trans (le_self_pow₀ (by norm_num) (by decide))
    linarith
  have hX1 : 1 < X := by linarith
  have hXpos : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos hX1
  have hD_rep_pos : 0 < D_rep := lt_of_lt_of_le (by positivity) hD_rep_ge
  have hlogX_rpow : Real.log X ≤ 16 * X ^ (1 / 16 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hXpos (1 / 16 : ℝ))
    rw [Real.log_rpow hXpos] at h1
    linarith
  have herr_origin : Q ≤ (1 / 100 : ℝ) * D_rep * X := by
    have hQ4 : Q ^ 4 ≤ X := by
      have h1 : Q ^ 4 ≤ (Q * Δ) ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by linarith) (by linarith)) 4
      exact h1.trans (hQΔ_pow_le 4 (by linarith))
    have h1 : (100 / c_S) * Q ^ 3 ≤ X :=
      (mul_le_mul_of_nonneg_right hB5_Q (by positivity)).trans
        (by linarith [show Q * Q ^ 3 = Q ^ 4 by ring])
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 / 100 : ℝ) * (c_S / Q ^ 2))
    have hlhs : (1 / 100 : ℝ) * (c_S / Q ^ 2) * ((100 / c_S) * Q ^ 3) = Q := by
      field_simp [hc_S.ne', show Q ≠ 0 by linarith]
    rw [hlhs] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hD_rep_ge (by norm_num)) hXpos.le)
  have herr_left : 3 * C_LO * Q * Real.log Q * (96 * Δ) ^ 4 * X ^ (-(1 / 2 : ℝ)) ≤
      (1 / 100 : ℝ) * D_rep * X := by
    have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg (by linarith)
    have hlogQ : Real.log Q ≤ Q := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < Q)]
    have hQΔ7 : Q ^ 5 * Δ ^ 4 ≤ X := by
      have h1 : Q ^ 5 * Δ ^ 4 ≤ (Q * Δ) ^ (5 : ℝ) := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
        have : Δ ^ 4 ≤ Δ ^ 5 := pow_le_pow_right₀ (by linarith) (by decide)
        exact mul_le_mul_of_nonneg_left this (by positivity)
      exact h1.trans (hQΔ_pow_le 5 (by linarith))
    have hXneg : X ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hXpos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hX1.le (by norm_num))
    calc 3 * C_LO * Q * Real.log Q * (96 * Δ) ^ 4 * X ^ (-(1 / 2 : ℝ))
        ≤ (3 * 96 ^ 4 * C_LO * 100 / c_S) * ((1 / 100 : ℝ) * (c_S / Q ^ 2)) *
            (Q ^ 4 * Δ ^ 4) * 1 := by
            have heq : (3 * 96 ^ 4 * C_LO * 100 / c_S) * ((1 / 100 : ℝ) * (c_S / Q ^ 2)) *
                (Q ^ 4 * Δ ^ 4) * 1 = 3 * C_LO * Q * Q * (96 * Δ) ^ 4 := by
              field_simp [hc_S.ne', show Q ≠ 0 by linarith]
            rw [heq]
            have h1 := mul_le_mul_of_nonneg_left hXneg
              (by positivity : 0 ≤ 3 * C_LO * Q * Real.log Q * (96 * Δ) ^ 4)
            have h2 : 3 * C_LO * Q * Real.log Q * (96 * Δ) ^ 4 ≤
                3 * C_LO * Q * Q * (96 * Δ) ^ 4 := by
              have := mul_le_mul_of_nonneg_left hlogQ (by positivity : 0 ≤ 3 * C_LO * Q)
              exact mul_le_mul_of_nonneg_right this (by positivity)
            linarith
      _ ≤ Q * ((1 / 100 : ℝ) * D_rep) * (Q ^ 4 * Δ ^ 4) * 1 := by
            have h1 := mul_le_mul hB4_Q
              (mul_le_mul_of_nonneg_left hD_rep_ge (by norm_num : (0 : ℝ) ≤ 1 / 100))
              (by positivity) (by positivity)
            have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Q ^ 4 * Δ ^ 4)
            linarith
      _ = (1 / 100 : ℝ) * D_rep * (Q ^ 5 * Δ ^ 4) := by ring
      _ ≤ (1 / 100 : ℝ) * D_rep * X := mul_le_mul_of_nonneg_left hQΔ7 (by positivity)
  have hQΔ4 : Q ^ 4 * Δ ≤ X ^ (1 / 4 : ℝ) := by
    have h1 : Q ^ 4 * Δ ≤ (Q * Δ) ^ (4 : ℕ) := by
      rw [mul_pow]
      have : Δ ≤ Δ ^ 4 := by
        calc Δ = Δ ^ 1 := (pow_one Δ).symm
          _ ≤ Δ ^ 4 := pow_le_pow_right₀ (by linarith) (by decide)
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h2 : (Q * Δ) ^ (16 : ℝ) ≤ X := hQΔ_pow_le 16 (by linarith)
    have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul hQΔ_pos.le] at h3
    norm_num at h3
    exact h1.trans h3
  have herr_pp : 16 * Q * Δ * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 ≤ (1 / 100 : ℝ) * D_rep * X := by
    have hlog2 : (Real.log X) ^ 2 ≤ 256 * X ^ (1 / 8 : ℝ) := by
      have h1 := pow_le_pow_left₀ hlogX.le hlogX_rpow 2
      have h2 : (16 * X ^ (1 / 16 : ℝ)) ^ 2 = 256 * X ^ (1 / 8 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (X ^ (1 / 16 : ℝ)) 2, ← Real.rpow_mul hXpos.le]; norm_num
      linarith
    have hX_pow : X ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ) * X ^ (1 / 8 : ℝ) ≤ X := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
      simpa using Real.rpow_le_rpow_of_exponent_le hX1.le (by norm_num : (1 / 4 : ℝ) + 1 / 2 + 1 / 8 ≤ 1)
    calc 16 * Q * Δ * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2
        ≤ 16 * Q * Δ * X ^ (1 / 2 : ℝ) * (256 * X ^ (1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ ≤ (500000 / c_S) * ((1 / 100 : ℝ) * (c_S / Q ^ 2)) *
            (Q ^ 3 * Δ * X ^ (1 / 2 : ℝ) * X ^ (1 / 8 : ℝ)) := by
          have heq : (500000 / c_S) * ((1 / 100 : ℝ) * (c_S / Q ^ 2)) *
              (Q ^ 3 * Δ * X ^ (1 / 2 : ℝ) * X ^ (1 / 8 : ℝ)) =
              5000 * Q * Δ * X ^ (1 / 2 : ℝ) * X ^ (1 / 8 : ℝ) := by
            field_simp [hc_S.ne', show Q ≠ 0 by linarith]; norm_num
          rw [heq]
          have hnn : 0 ≤ Q * Δ * X ^ (1 / 2 : ℝ) * X ^ (1 / 8 : ℝ) := by positivity
          linarith
      _ ≤ Q * ((1 / 100 : ℝ) * D_rep) * (Q ^ 3 * Δ * X ^ (1 / 2 : ℝ) * X ^ (1 / 8 : ℝ)) := by
          have h1 := mul_le_mul hB6_Q
            (mul_le_mul_of_nonneg_left hD_rep_ge (by norm_num : (0 : ℝ) ≤ 1 / 100))
            (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 / 100 : ℝ) * D_rep * ((Q ^ 4 * Δ) * X ^ (1 / 2 : ℝ) * X ^ (1 / 8 : ℝ)) := by ring
      _ ≤ (1 / 100 : ℝ) * D_rep * (X ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ) * X ^ (1 / 8 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQΔ4 (by positivity)) (by positivity)
      _ ≤ (1 / 100 : ℝ) * D_rep * X := mul_le_mul_of_nonneg_left hX_pow (by positivity)
  have hP_mul : (11 / 200 : ℝ) * D_rep * X ≤ P_card * (8 * Q * Δ * Real.log X) := by linarith
  have hneed : X ^ (1 / 2 : ℝ) * (8 * Q * Δ * Real.log X) ≤ (11 / 200 : ℝ) * D_rep * X := by
    have hX_pow : X ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ) * X ^ (1 / 16 : ℝ) ≤ X := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
      simpa using Real.rpow_le_rpow_of_exponent_le hX1.le (by norm_num : (1 / 4 : ℝ) + 1 / 2 + 1 / 16 ≤ 1)
    calc X ^ (1 / 2 : ℝ) * (8 * Q * Δ * Real.log X)
        ≤ X ^ (1 / 2 : ℝ) * (8 * Q * Δ * (16 * X ^ (1 / 16 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogX_rpow (by positivity)) (by positivity)
      _ ≤ (500000 / c_S) * ((11 / 200 : ℝ) * (c_S / Q ^ 2)) *
            (Q ^ 3 * Δ * X ^ (1 / 2 : ℝ) * X ^ (1 / 16 : ℝ)) := by
          have heq : (500000 / c_S) * ((11 / 200 : ℝ) * (c_S / Q ^ 2)) *
              (Q ^ 3 * Δ * X ^ (1 / 2 : ℝ) * X ^ (1 / 16 : ℝ)) =
              27500 * Q * Δ * X ^ (1 / 2 : ℝ) * X ^ (1 / 16 : ℝ) := by
            field_simp [hc_S.ne', show Q ≠ 0 by linarith]; norm_num
          rw [heq]
          have hnn : 0 ≤ Q * Δ * X ^ (1 / 2 : ℝ) * X ^ (1 / 16 : ℝ) := by positivity
          linarith
      _ ≤ Q * ((11 / 200 : ℝ) * D_rep) * (Q ^ 3 * Δ * X ^ (1 / 2 : ℝ) * X ^ (1 / 16 : ℝ)) := by
          have h1 := mul_le_mul hB6_Q
            (mul_le_mul_of_nonneg_left hD_rep_ge (by norm_num : (0 : ℝ) ≤ 11 / 200))
            (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (11 / 200 : ℝ) * D_rep * ((Q ^ 4 * Δ) * X ^ (1 / 2 : ℝ) * X ^ (1 / 16 : ℝ)) := by ring
      _ ≤ (11 / 200 : ℝ) * D_rep * (X ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ) * X ^ (1 / 16 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQΔ4 (by positivity)) (by positivity)
      _ ≤ (11 / 200 : ℝ) * D_rep * X := mul_le_mul_of_nonneg_left hX_pow (by positivity)
  exact le_of_mul_le_mul_right (hneed.trans hP_mul) (by positivity)

/-- **Theorem 2.** There exist `L ≥ 10` and `Q₀ ≥ 4` such that for every `Q ≥ Q₀`,
every reduced residue class modulo `Q` and all `Δ ≥ 2` and `X ≥ (Q * Δ)^L`, the class
contains at least `√X` primes in `(X - X / Δ, X]`. The proof chooses `Q₀ ≥ 1024`. -/
theorem effective_shortInterval_linnik :
    ∃ (L : ℝ) (Q₀ : ℕ), 10 ≤ L ∧ 4 ≤ Q₀ ∧
      ∀ {Q a : ℕ}, Q₀ ≤ Q → Nat.Coprime a Q →
        ∀ {X Δ : ℝ}, 2 ≤ Δ → ((Q : ℝ) * Δ) ^ L ≤ X →
          X ^ (1 / 2 : ℝ) ≤
            (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
              X - X / Δ < (q : ℝ) ∧ (q : ℝ) ≤ X ∧ q.Prime ∧ q ≡ a [MOD Q]).card : ℝ) := by
  obtain ⟨_, _, ⟨c_ZFR, hc_ZFR, C_LO, hCLO, hZFR⟩,
      ⟨δ₀, hδ₀, hδ₀_lt, C_ZDE, hC_ZDE, c_ZDE, hc_ZDE, hZD⟩, hExplicit, _, _⟩ :=
    heckeTate_analyticZeros_explicitFormula_and_primeIdeal.{0, 0}
  obtain ⟨c_Stark, hc_Stark, hStark⟩ := stark_rayClass_ratModulus
  set c_S : ℝ := min 1 c_Stark
  have hc_S : 0 < c_S := lt_min zero_lt_one hc_Stark
  have hc_S_le1 : c_S ≤ 1 := min_le_left _ _
  have hc_S_leS : c_S ≤ c_Stark := min_le_right _ _
  -- Effective exponent L: large enough that all error ratios vanish simultaneously
  set A_zde : ℝ := 2 * Real.log (100 * C_ZDE + 100) / c_ZFR + 1
  have hA_zde_pos : 0 < A_zde := by
    have : (1 : ℝ) ≤ 100 * C_ZDE + 100 := by linarith
    have := Real.log_nonneg this
    dsimp only [A_zde]; positivity
  set L : ℝ := max 40 (max (30 / δ₀) (12 * (2 * c_ZDE + A_zde) + 20))
  have hL40 : 40 ≤ L := le_max_left _ _
  have hL_δ : 30 / δ₀ ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL_zde : 12 * (2 * c_ZDE + A_zde) + 20 ≤ L := le_trans (le_max_right _ _) (le_max_right _ _)
  -- Effective modulus threshold Q₀: absorbs all absolute constants into a single power of Q
  set B_const : ℝ := max 1024 (max (Real.exp (2 * c_ZFR))
    (max (3200 * C_LO / c_S) (max (3 * 96 ^ 4 * C_LO * 100 / c_S)
      (max (100 / c_S) (500000 / c_S)))))
  have hB_pos : 0 < B_const := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set Q₀ : ℕ := max 1024 (⌈B_const ^ 2⌉₊ + 1)
  have hQ₀_ge : 1024 ≤ Q₀ := le_max_left _ _
  refine ⟨L, Q₀, by linarith, by omega, fun {Q a} hQ hcop {X Δ} hΔ hX_ge ↦ ?_⟩
  classical
  have hQ_pos : 0 < Q := by omega
  have hQd : Q ≠ 0 := hQ_pos.ne'
  have hQ2 : 2 ≤ Q := by omega
  have hQ1024 : (1024 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (le_trans hQ₀_ge hQ)
  have hB_le_Q : B_const ≤ (Q : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : B_const ^ 2 ≤ (Q : ℝ) := by
      have h2 : (⌈B_const ^ 2⌉₊ : ℝ) ≤ (Q : ℝ) := by
        exact_mod_cast (show ⌈B_const ^ 2⌉₊ ≤ Q by
          have := le_trans (le_max_right 1024 _) hQ; omega)
      exact (Nat.le_ceil _).trans h2
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le h1
  have hQΔ_ge : (2048 : ℝ) ≤ (Q : ℝ) * Δ := by nlinarith
  have hQΔ_pos : (0 : ℝ) < (Q : ℝ) * Δ := by linarith
  have hX_gt4 : 4 ≤ X := by
    have h1 : (2048 : ℝ) ^ (40 : ℝ) ≤ ((Q : ℝ) * Δ) ^ L :=
      (Real.rpow_le_rpow (by positivity) hQΔ_ge (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hL40)
    have h2 : (4 : ℝ) ≤ (2048 : ℝ) ^ (40 : ℝ) := by
      rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have : (4 : ℝ) ≤ 2048 := by norm_num
      exact this.trans (le_self_pow₀ (by norm_num) (by decide))
    linarith
  have hX1 : 1 < X := by linarith
  have hXpos : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos hX1
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have he4 : Real.exp 1 ≤ X := le_trans (by linarith [Real.exp_one_lt_d9]) hX_gt4
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he4
  have hQΔ_pow_le (e : ℝ) (he : e ≤ L) : ((Q : ℝ) * Δ) ^ e ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) he).trans hX_ge
  -- Unpack analytic bounds for 𝔪 = ratModulus Q hQd
  set 𝔪 := ratModulus Q hQd
  set c_a : RayClassGroup 𝔪 := (ratModulusEquivZMod Q hQd).symm (ZMod.unitOfCoprime a hcop)
  obtain ⟨hBand, hLeft, exc, hExc_some, hExc_zfr⟩ := hZFR ℚ 𝔪
  have hcond_eq : (modulusAnalyticConductor ℚ 𝔪 : ℝ) = (Q : ℝ) := by
    exact_mod_cast modulusAnalyticConductor_ratModulus hQd
  -- Define T₁ = (32 * Q * Δ)^5 and M₁ = Q * T₁
  set T₁ : ℝ := (32 * (Q : ℝ) * Δ) ^ 5
  have hT₁_ge4 : 4 ≤ T₁ := by
    dsimp only [T₁]
    have : (4 : ℝ) ≤ 32 * (Q : ℝ) * Δ := by nlinarith
    exact this.trans (le_self_pow₀ (by linarith) (by decide))
  set M₁ : ℝ := (Q : ℝ) * T₁
  have h32_le_QΔ : 32 * (Q : ℝ) * Δ ≤ ((Q : ℝ) * Δ) ^ 2 := by nlinarith
  have hT₁_le : T₁ ≤ ((Q : ℝ) * Δ) ^ 10 := by
    dsimp only [T₁]
    calc (32 * (Q : ℝ) * Δ) ^ 5 ≤ (((Q : ℝ) * Δ) ^ 2) ^ 5 :=
          pow_le_pow_left₀ (by positivity) h32_le_QΔ 5
      _ = ((Q : ℝ) * Δ) ^ 10 := by ring
  have hM₁_le_12 : M₁ ≤ ((Q : ℝ) * Δ) ^ 12 := by
    have hQ_le : (Q : ℝ) ≤ ((Q : ℝ) * Δ) ^ 2 := by nlinarith
    dsimp only [M₁]
    calc (Q : ℝ) * T₁ ≤ ((Q : ℝ) * Δ) ^ 2 * ((Q : ℝ) * Δ) ^ 10 :=
          mul_le_mul hQ_le hT₁_le (by positivity) (by positivity)
      _ = ((Q : ℝ) * Δ) ^ 12 := by ring
  have hM₁_le_X : M₁ ≤ X := by
    refine hM₁_le_12.trans ?_
    simpa [Real.rpow_natCast] using hQΔ_pow_le 12 (by linarith)
  have hM₁_ge8 : 8 ≤ M₁ := by dsimp only [M₁]; nlinarith
  -- Lower bound on D_rep via Stark's effective bound
  have hQ_rpow_le : (Q : ℝ) ^ (1 / 2 : ℝ) ≤ (Q : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (Q : ℝ)) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hB_le_Q_lin : B_const ≤ (Q : ℝ) := hB_le_Q.trans hQ_rpow_le
  have hExc_prop : ∀ χ₁ β₁, exc = some (χ₁, β₁) →
      IsRealGaloisChar χ₁ ∧ 0 < β₁ ∧ β₁ < 1 ∧
      rayClassHeckeL χ₁ (β₁ : ℂ) = 0 ∧ deriv (rayClassHeckeL χ₁) (β₁ : ℂ) ≠ 0 := by
    intro χ₁ β₁ hexc
    obtain ⟨hreal, hβlo, hβ1, hzero, hderiv⟩ := hExc_some χ₁ β₁ hexc
    rw [hcond_eq, Module.finrank_self, pow_one] at hβlo
    have hβ0 : 0 < β₁ := by
      have h2c : Real.exp (2 * c_ZFR) ≤ (Q : ℝ) :=
        (le_trans (le_max_left _ _) (le_max_right _ _)).trans hB_le_Q_lin
      have hlog3Q : 2 * c_ZFR ≤ Real.log ((Q : ℝ) * 3) := by
        have h1 : Real.exp (2 * c_ZFR) ≤ (Q : ℝ) * 3 := by linarith
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
      have hdiv : c_ZFR / Real.log ((Q : ℝ) * 3) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    exact ⟨hreal, hβ0, hβ1, hzero, hderiv⟩
  have hD_rep_ge : c_S / (Q : ℝ) ^ 2 ≤ repFactor X exc := by
    cases hexc : exc with
    | none =>
      simp only [repFactor]
      rw [div_le_one (by positivity)]; nlinarith only [hQ1024, hc_S_le1]
    | some p =>
      rcases p with ⟨χ₁, β₁⟩
      obtain ⟨hreal, hβ0, hβ1, hzero, _⟩ := hExc_prop χ₁ β₁ hexc
      simp only [repFactor]
      have hst := hStark hQd hreal hβ0 hβ1 hzero
      have hlogQ_le_X : Real.log (Q : ℝ) ≤ Real.log X :=
        Real.log_le_log (by positivity) (by
          have : (Q : ℝ) ≤ ((Q : ℝ) * Δ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]; exact le_mul_of_one_le_right (by linarith) (by linarith)
          exact this.trans (hQΔ_pow_le 1 (by linarith)))
      have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos (by linarith)
      refine le_min (by rw [div_le_one (by positivity)]; nlinarith only [hQ1024, hc_S_le1]) ?_
      calc c_S / (Q : ℝ) ^ 2 ≤ c_Stark / (Q : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hc_S_leS (by positivity)
        _ = (c_Stark / ((Q : ℝ) ^ 2 * Real.log (Q : ℝ))) * Real.log (Q : ℝ) := by
            field_simp [hlogQ_pos.ne']
        _ ≤ (1 - β₁) * Real.log X :=
            mul_le_mul hst hlogQ_le_X hlogQ_pos.le (by linarith)
  have hD_rep_pos : 0 < repFactor X exc := lt_of_lt_of_le (by positivity) hD_rep_ge
  -- Check r_small for Region C
  have hr_small : (M₁ ^ (2 * c_ZDE) / X) ^ (c_ZFR / Real.log ((Q : ℝ) * (T₁ + 3))) ≤
      1 / (100 * C_ZDE + 100) :=
    effective_shortInterval_r_small hc_ZFR hC_ZDE hc_ZDE rfl hA_zde_pos hL_zde
      hQ1024 hΔ hX_ge hT₁_ge4 rfl hM₁_le_12
  -- Prepare hZD_bound for Region C
  have hZD_bound : ∀ σ : ℝ, 1 - δ₀ ≤ σ → σ < 1 →
      (∑ χ : RayClassCharacter 𝔪,
        TauCeti.zeroCount (rayClassHeckeL χ) Set.univ (excZeroBox hQd exc χ σ T₁) : ℝ) ≤
      C_ZDE * repFactor X exc * M₁ ^ (c_ZDE * (1 - σ)) := by
    intro σ hσ_lo hσ_lt1
    have hZD_inst := hZD ℚ 𝔪 σ T₁ hσ_lo hσ_lt1 (by linarith)
    rw [hcond_eq, Module.finrank_self, pow_one] at hZD_inst
    cases hexc : exc with
    | none =>
      simp only [repFactor, excZeroBox, mul_one]
      have heq : (rayClassFamilyZeroCount ℚ 𝔪 σ T₁ : ℝ) =
          ∑ χ : RayClassCharacter 𝔪, (TauCeti.zeroCount (rayClassHeckeL χ) Set.univ (zeroBox σ T₁) : ℝ) := by
        rw [rayClassFamilyZeroCount_def, finsum_eq_sum_of_fintype, Nat.cast_sum]
        simp_rw [rayClassZeroCount_def]
      rw [← heq]; exact hZD_inst.1
    | some p =>
      rcases p with ⟨χ₁, β₁⟩
      obtain ⟨hreal, hβ0, hβ1, hzero, _⟩ := hExc_prop χ₁ β₁ hexc
      have h2 := hZD_inst.2 χ₁ β₁ hreal hβ0 hβ1 hzero
      have heq : (rayClassFamilyZeroCountExcept ℚ 𝔪 χ₁ β₁ σ T₁ : ℝ) =
          ∑ χ : RayClassCharacter 𝔪,
            (TauCeti.zeroCount (rayClassHeckeL χ) Set.univ
              (if χ = χ₁ then zeroBox σ T₁ \ {(β₁ : ℂ)} else zeroBox σ T₁) : ℝ) := by
        rw [rayClassFamilyZeroCountExcept_def, finsum_eq_sum_of_fintype, Nat.cast_sum]
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        split_ifs
        · rfl
        · rw [rayClassZeroCount_def]
      simp only [repFactor, excZeroBox]
      rw [← heq]
      have hmin_le : min 1 ((1 - β₁) * Real.log M₁) ≤ min 1 ((1 - β₁) * Real.log X) :=
        min_le_min_left 1 (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hM₁_le_X) (by linarith))
      exact h2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmin_le hC_ZDE.le) (Real.rpow_nonneg (by positivity) _))
  -- Apply the explicit formula with narrowWeight h
  set h : ℝ := 1 / (2 * Δ * Real.log X)
  have hh : 0 < h := by dsimp only [h]; positivity
  have hh1 : h ≤ 1 / 2 := by
    dsimp only [h]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hadm : IsAdmissibleContourWeight (narrowWeight h) :=
    isAdmissibleContourWeight_narrowWeight hh hh1
  have hEF := fun χ : RayClassCharacter 𝔪 ↦ hExplicit ℚ 𝔪 χ hadm hX1
  have hsum_ef :
      (∑ χ : RayClassCharacter 𝔪, (((χ c_a)⁻¹ : ℂˣ) : ℂ) *
        ((Real.log X : ℂ)⁻¹ * ∑ᶠ n : ℕ, rayClassLogDerivCoeff χ n *
          (narrowWeight h (Real.log (n : ℝ) / Real.log X) : ℂ))) =
      (∑ χ : RayClassCharacter 𝔪, (((χ c_a)⁻¹ : ℂˣ) : ℂ) *
        (Set.indicator ({1} : Set (RayClassCharacter 𝔪))
          (fun _ ↦ bilatLaplace (narrowWeight h) (-(Real.log X : ℂ))) χ -
        ∑' ρ : ℂ, criticalStrip.indicator (fun ρ : ℂ ↦
          (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
            bilatLaplace (narrowWeight h) (-ρ * (Real.log X : ℂ))) ρ)) -
      (∑ χ : RayClassCharacter 𝔪, (((χ c_a)⁻¹ : ℂˣ) : ℂ) *
        ((analyticOrderNatAt (rayClassHeckeL χ) 0 : ℂ) * bilatLaplace (narrowWeight h) 0)) +
      (∑ χ : RayClassCharacter 𝔪, (((χ c_a)⁻¹ : ℂˣ) : ℂ) *
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t : ℝ, (-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
              rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))) *
            bilatLaplace (narrowWeight h)
              (-(-1 / 2 + (t : ℂ) * Complex.I) * (Real.log X : ℂ)))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [(hEF χ).2.2]; ring
  -- Combine all real-part bounds
  have hre_ef := congrArg Complex.re hsum_ef
  rw [Complex.add_re, Complex.sub_re] at hre_ef
  have hmain_bd := main_sub_exc_re_ge hQd hh hh1 hX1 hΔ rfl c_a exc hExc_prop (fun χ ↦ (hEF χ).1)
  have hzero_bd := total_nonexc_zero_sum_le hQd hQ2 hc_ZFR hCLO hδ₀ hδ₀_lt hC_ZDE hc_ZDE
    hX1 hΔ hT₁_ge4 hM₁_le_X hD_rep_pos.le hr_small hBand exc
    (fun χ ρ hcs hzr hne ↦ by simpa [hcond_eq] using hExc_zfr χ ρ hcs hzr hne)
    hZD_bound (fun χ ↦ (hEF χ).1)
  have horigin_bd : (∑ χ : RayClassCharacter 𝔪, (((χ c_a)⁻¹ : ℂˣ) : ℂ) *
      ((analyticOrderNatAt (rayClassHeckeL χ) 0 : ℂ) * bilatLaplace (narrowWeight h) 0)).re ≤ (Q : ℝ) :=
    (Complex.re_le_norm _).trans (narrow_origin_sum_norm_le hQd hh (fun χ ↦ (hLeft χ).2.1) c_a)
  set z_left : ℂ := ∑ χ : RayClassCharacter 𝔪, (((χ c_a)⁻¹ : ℂˣ) : ℂ) *
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, (-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
            rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))) *
          bilatLaplace (narrowWeight h)
            (-(-1 / 2 + (t : ℂ) * Complex.I) * (Real.log X : ℂ)))
  have hleft_bd : -z_left.re ≤
      3 * C_LO * (Q : ℝ) * Real.log (Q : ℝ) * (96 * Δ) ^ 4 * X ^ (-(1 / 2 : ℝ)) := by
    calc -z_left.re ≤ |z_left.re| := neg_le_abs _
      _ ≤ ‖z_left‖ := Complex.abs_re_le_norm _
      _ ≤ _ := narrow_left_vertical_sum_norm_le hQd hQ2 hCLO hX1 hΔ (fun χ ↦ (hLeft χ).2.2) c_a
  have hQd_lt : (Q : ℝ) < X - X / Δ := by
    have h2 : X / Δ ≤ X / 2 := div_le_div_of_nonneg_left hXpos.le two_pos hΔ
    have h3 : (Q : ℝ) < X / 2 := by
      have h4 : 4 * (Q : ℝ) ≤ ((Q : ℝ) * Δ) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have h2Q : 2 * (Q : ℝ) ≤ (Q : ℝ) * Δ := by nlinarith only [hQ1024, hΔ]
        nlinarith only [hQ1024, h2Q]
      have h5 := h4.trans (hQΔ_pow_le 2 (by linarith))
      linarith
    linarith
  have hlhs_bd := narrow_lhs_re_le_primeCount_add hQd hcop hX_gt4 hΔ hQd_lt
  have hB3_Q : 3200 * C_LO / c_S ≤ (Q : ℝ) :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hB_le_Q_lin
  have hB4_Q : 3 * 96 ^ 4 * C_LO * 100 / c_S ≤ (Q : ℝ) :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_max_right _ _)))).trans hB_le_Q_lin
  have hB5_Q : 100 / c_S ≤ (Q : ℝ) :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))).trans hB_le_Q_lin
  have hB6_Q : 500000 / c_S ≤ (Q : ℝ) :=
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))).trans hB_le_Q_lin
  have hmaster :
      (1 / 8 : ℝ) * repFactor X exc * X -
        (16 * C_LO * (Q : ℝ) * (Real.log (Q : ℝ) + 1) * (16 * Δ) ^ 4 * X / T₁ ^ 2 +
         4 * C_LO * (Q : ℝ) * T₁ * (Real.log (Q : ℝ) + Real.log (T₁ + 3)) * X ^ (1 - δ₀) +
         (1 / 50 : ℝ) * repFactor X exc * X) -
        (Q : ℝ) -
        3 * C_LO * (Q : ℝ) * Real.log (Q : ℝ) * (96 * Δ) ^ 4 * X ^ (-(1 / 2 : ℝ)) ≤
      (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
        X - X / Δ < (q : ℝ) ∧ (q : ℝ) ≤ X ∧ q.Prime ∧ q ≡ a [MOD Q]).card : ℝ) *
        (8 * (Q : ℝ) * Δ * Real.log X) +
        16 * (Q : ℝ) * Δ * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 := by
    linarith
  exact effective_shortInterval_error_assembly hCLO hδ₀ hc_S hL40 hL_δ hQ1024 hΔ hX_ge
    rfl hT₁_ge4 rfl hM₁_le_12 hD_rep_ge hB3_Q hB4_Q hB5_Q hB6_Q hmaster

end MersennePrimes.ShortIntervalLinnik
