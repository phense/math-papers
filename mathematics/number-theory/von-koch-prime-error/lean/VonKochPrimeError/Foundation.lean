module

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.NumberTheory.PrimeCounting.ModifiedMertens.SchoenfeldTheta
public import PaperLib.NumberTheory.RiemannHypothesis.VonKoch
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.PrimeCounting

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HannExplicitFormula
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSums
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Abel identities and the two-band Hann estimate

The smoothing argument adapts PaperLib's SchoenfeldTheta, retaining a larger
linear coefficient and allowing the split height to vary independently of the endpoint.
-/

public section

open Asymptotics Complex Filter Finset MeasureTheory Real Set
open scoped Topology

namespace MathPapers.VonKochPrimeError

/-! ### 1. Unconditional Exact Abel Summation and Transfer Identities -/

private lemma intervalIntegrable_logIntegral_div_self {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ ↦ TauCeti.Real.logIntegral t / t) volume a b := by
  have hcont : ContinuousOn (fun t : ℝ ↦ TauCeti.Real.logIntegral t / t) (Ioi 1) := by
    refine TauCeti.Real.differentiableOn_logIntegral.continuousOn.div continuousOn_id ?_
    intro t ht
    exact (zero_lt_one.trans ht).ne'
  refine (hcont.mono fun t ht ↦ ?_).intervalIntegrable
  rw [Set.mem_uIcc] at ht
  rcases ht with ht | ht
  · exact lt_of_lt_of_le ha ht.1
  · exact lt_of_lt_of_le hb ht.1

private lemma intervalIntegrable_primeCounting_div_self {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ ↦ (⌊t⌋₊.primeCounting : ℝ) / t) volume 2 x := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
  have hmono : Monotone (fun t : ℝ ↦ (⌊t⌋₊.primeCounting : ℝ)) := fun a b hab ↦
    Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono hab))
  have hmeas : Measurable (fun t : ℝ ↦ (⌊t⌋₊.primeCounting : ℝ) / t) :=
    hmono.measurable.div measurable_id
  have hdom : IntegrableOn (fun _ : ℝ ↦ (⌊x⌋₊.primeCounting : ℝ) / 2) (Ioc 2 x) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht_pos : 0 < t := by linarith [ht.1]
  have hnum_le : (⌊t⌋₊.primeCounting : ℝ) ≤ (⌊x⌋₊.primeCounting : ℝ) := hmono ht.2
  rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) ht_pos.le)]
  exact div_le_div₀ (Nat.cast_nonneg _) hnum_le (by norm_num) ht.1.le

lemma logIntegral_mono {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    TauCeti.Real.logIntegral a ≤ TauCeti.Real.logIntegral b := by
  rw [TauCeti.Real.logIntegral_def, TauCeti.Real.logIntegral_def]
  have ha1 : 1 < a := one_lt_two.trans_le ha
  have hb1 : 1 < b := ha1.trans_le hab
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (TauCeti.Real.intervalIntegrable_inv_log_pow 1 one_lt_two ha1)
    (TauCeti.Real.intervalIntegrable_inv_log_pow 1 ha1 hb1)
  have htail := TauCeti.Real.integral_inv_log_pow_nonneg 1 ha1 hab
  simp only [pow_one] at hsplit htail
  linarith

/-- Exact integration-by-parts identity for the offset logarithmic integral `TauCeti.Real.logIntegral`:
`Li(x) * log x - ∫ t in 2..x, Li(t) / t = x - 2` for all `x ≥ 2`. -/
theorem logIntegral_mul_log_sub_integral_eq {x : ℝ} (hx : 2 ≤ x) :
    TauCeti.Real.logIntegral x * Real.log x -
        ∫ t in (2 : ℝ)..x, TauCeti.Real.logIntegral t / t = x - 2 := by
  have hint_Li : IntervalIntegrable (fun t : ℝ ↦ TauCeti.Real.logIntegral t / t) volume 2 x :=
    intervalIntegrable_logIntegral_div_self one_lt_two (one_lt_two.trans_le hx)
  have hint_all :
      IntervalIntegrable (fun t : ℝ ↦ 1 + TauCeti.Real.logIntegral t / t) volume 2 x :=
    intervalIntegrable_const.add hint_Li
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (2 : ℝ)) (b := x)
    (f := fun t : ℝ ↦ TauCeti.Real.logIntegral t * Real.log t)
    (f' := fun t : ℝ ↦ 1 + TauCeti.Real.logIntegral t / t)
    (fun t ht ↦ by
      rw [Set.mem_uIcc] at ht
      have ht2 : 2 ≤ t := by rcases ht with h | h <;> linarith [h.1]
      have ht1 : 1 < t := one_lt_two.trans_le ht2
      have ht0 : t ≠ 0 := (zero_lt_one.trans ht1).ne'
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
      have hd := (TauCeti.Real.hasDerivAt_logIntegral ht1).mul (Real.hasDerivAt_log ht0)
      refine hd.congr_deriv ?_
      field_simp [hlog0, ht0])
    hint_all
  rw [TauCeti.Real.logIntegral_two, zero_mul, sub_zero,
    intervalIntegral.integral_add intervalIntegrable_const hint_Li,
    intervalIntegral.integral_const, smul_eq_mul, mul_one] at hFTC
  linarith

/-- Exact reverse Abel summation identity expressing `Chebyshev.theta x - x` in terms of
`π(⌊x⌋₊) - Li(x)` for all `x ≥ 2`. -/
theorem theta_sub_self_eq_primeCounting_sub_logIntegral {x : ℝ} (hx : 2 ≤ x) :
    Chebyshev.theta x - x =
      ((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x) * Real.log x - 2 -
        ∫ t in (2 : ℝ)..x, ((⌊t⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral t) / t := by
  have hth := Chebyshev.theta_eq_primeCounting_mul_log_sub_integral hx
  have hli := logIntegral_mul_log_sub_integral_eq hx
  have hint_pi := intervalIntegrable_primeCounting_div_self hx
  have hint_Li := intervalIntegrable_logIntegral_div_self one_lt_two (one_lt_two.trans_le hx)
  have hsub :
      (∫ t in (2 : ℝ)..x, (⌊t⌋₊.primeCounting : ℝ) / t) -
          (∫ t in (2 : ℝ)..x, TauCeti.Real.logIntegral t / t) =
        ∫ t in (2 : ℝ)..x, ((⌊t⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral t) / t := by
    rw [← intervalIntegral.integral_sub hint_pi hint_Li]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  linarith

lemma intervalIntegrable_theta_sub_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable
      (fun t : ℝ ↦ (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)) volume 2 x := by
  have hint_theta :
      IntervalIntegrable (fun t : ℝ ↦ Chebyshev.theta t / (t * (Real.log t) ^ 2)) volume 2 x := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hx, ← integrableOn_Icc_iff_integrableOn_Ioc]
    exact Chebyshev.integrableOn_theta_div_id_mul_log_sq x
  have hint_inv2 : IntervalIntegrable (fun t : ℝ ↦ ((Real.log t) ^ 2)⁻¹) volume 2 x :=
    TauCeti.Real.intervalIntegrable_inv_log_pow 2 one_lt_two (one_lt_two.trans_le hx)
  refine (hint_theta.sub hint_inv2).congr fun t ht ↦ ?_
  rw [Set.uIoc_of_le hx] at ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
  field_simp [ht0, hlogt]

/-- Exact forward Abel summation identity expressing `π(⌊x⌋₊) - Li(x)` in terms of
`Chebyshev.theta x - x` for all `x ≥ 2`. -/
theorem primeCounting_sub_logIntegral_eq_theta_sub_self {x : ℝ} (hx : 2 ≤ x) :
    ((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x) =
      (Chebyshev.theta x - x) / Real.log x + 2 / Real.log 2 +
        ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2) := by
  have hpi := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx
  have hli := TauCeti.Real.logIntegral_eq_div_log_sub_add hx
  have hint_theta :
      IntervalIntegrable (fun t : ℝ ↦ Chebyshev.theta t / (t * (Real.log t) ^ 2)) volume 2 x := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hx, ← integrableOn_Icc_iff_integrableOn_Ioc]
    exact Chebyshev.integrableOn_theta_div_id_mul_log_sq x
  have hint_inv2 : IntervalIntegrable (fun t : ℝ ↦ ((Real.log t) ^ 2)⁻¹) volume 2 x :=
    TauCeti.Real.intervalIntegrable_inv_log_pow 2 one_lt_two (one_lt_two.trans_le hx)
  have hint_sub :
      (∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * (Real.log t) ^ 2)) -
          (∫ t in (2 : ℝ)..x, ((Real.log t) ^ 2)⁻¹) =
        ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2) := by
    rw [← intervalIntegral.integral_sub hint_theta hint_inv2]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    field_simp [ht0, hlogt]
  rw [hpi, hli, ← hint_sub]
  ring

/-- Unconditional transfer: if `|ψ(x) - x| < C x^(1/2 + ε)` for every `ε > 0`, then the same
`O(x^(1/2 + ε))` family of bounds holds for `|θ(x) - x|`. -/
theorem exists_abs_theta_sub_lt_rpow_of_psi
    (hpsi : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x →
      |Chebyshev.psi x - x| < C * x ^ ((1 / 2 : ℝ) + ε)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x →
      |Chebyshev.theta x - x| < C * x ^ ((1 / 2 : ℝ) + ε) := by
  intro ε hε
  obtain ⟨C₁, hC₁, hbd⟩ := hpsi ε hε
  refine ⟨C₁ + 2 / ε, by positivity, fun x hx1 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hdiff : |Chebyshev.psi x - Chebyshev.theta x| ≤
      (2 / ε) * x ^ ((1 / 2 : ℝ) + ε) := by
    have hlog_le : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx_pos.le hε
    calc |Chebyshev.psi x - Chebyshev.theta x|
        ≤ 2 * Real.sqrt x * Real.log x := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx1.le
      _ ≤ 2 * x ^ (1 / 2 : ℝ) * (x ^ ε / ε) := by
          rw [Real.sqrt_eq_rpow]
          gcongr
      _ = (2 / ε) * (x ^ (1 / 2 : ℝ) * x ^ ε) := by ring
      _ = (2 / ε) * x ^ ((1 / 2 : ℝ) + ε) := by rw [← Real.rpow_add hx_pos]
  have htri : |Chebyshev.theta x - x| ≤
      |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := by
    have hid : Chebyshev.theta x - x =
        (Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x) := by ring
    rw [hid]
    exact abs_sub _ _
  calc |Chebyshev.theta x - x|
      ≤ |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := htri
    _ < C₁ * x ^ ((1 / 2 : ℝ) + ε) + (2 / ε) * x ^ ((1 / 2 : ℝ) + ε) :=
        add_lt_add_of_lt_of_le (hbd x hx1) hdiff
    _ = (C₁ + 2 / ε) * x ^ ((1 / 2 : ℝ) + ε) := by ring

/-- Unconditional transfer: if `|π(⌊x⌋₊) - Li(x)| ≤ C x^(1/2 + ε)` on `[2, ∞)` for every
`ε > 0`, then `|θ(x) - x| < C' x^(1/2 + ε)` on `(1, ∞)` for every `ε > 0`. -/
theorem exists_abs_theta_sub_lt_rpow_of_primeCounting_sub_logIntegral
    (hpi : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| ≤ C * x ^ ((1 / 2 : ℝ) + ε)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x →
      |Chebyshev.theta x - x| < C * x ^ ((1 / 2 : ℝ) + ε) := by
  intro ε hε
  obtain ⟨C₁, hC₁, hbd⟩ := hpi (ε / 2) (half_pos hε)
  set C : ℝ := 2 * C₁ / ε + 2 + 2 * C₁ + 3
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun x hx1 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hexp_ge1 : 1 ≤ x ^ ((1 / 2 : ℝ) + ε) := Real.one_le_rpow hx1.le (by positivity)
  rcases lt_or_ge x 2 with hx_lt2 | hx2
  · rw [Chebyshev.theta_eq_zero_of_lt_two hx_lt2, zero_sub, abs_neg, abs_of_pos hx_pos]
    have h2_le_C : (2 : ℝ) ≤ C := by
      dsimp only [C]
      have : 0 < 2 * C₁ / ε := by positivity
      linarith
    calc x < 2 := hx_lt2
      _ ≤ C * 1 := by linarith
      _ ≤ C * x ^ ((1 / 2 : ℝ) + ε) := mul_le_mul_of_nonneg_left hexp_ge1 hC_pos.le
  · have hid := theta_sub_self_eq_primeCounting_sub_logIntegral hx2
    have hterm1 :
        |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x) * Real.log x| ≤
          (2 * C₁ / ε) * x ^ ((1 / 2 : ℝ) + ε) := by
      have hlog_le : Real.log x ≤ x ^ (ε / 2) / (ε / 2) :=
        Real.log_le_rpow_div hx_pos.le (half_pos hε)
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      rw [abs_mul, abs_of_nonneg hlog_nn]
      calc |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| * Real.log x
          ≤ (C₁ * x ^ ((1 / 2 : ℝ) + ε / 2)) * (x ^ (ε / 2) / (ε / 2)) :=
            mul_le_mul (hbd x hx2) hlog_le hlog_nn (by positivity)
        _ = (2 * C₁ / ε) * (x ^ ((1 / 2 : ℝ) + ε / 2) * x ^ (ε / 2)) := by
            field_simp [hε.ne']
        _ = (2 * C₁ / ε) * x ^ ((1 / 2 : ℝ) + ε) := by
            rw [← Real.rpow_add hx_pos]; congr 2; ring
    have hterm2 : |(2 : ℝ)| ≤ 2 * x ^ ((1 / 2 : ℝ) + ε) := by
      rw [abs_of_pos (by norm_num)]
      linarith
    have hterm3 :
        |∫ t in (2 : ℝ)..x,
            ((⌊t⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral t) / t| ≤
          (2 * C₁) * x ^ ((1 / 2 : ℝ) + ε) := by
      have hint_diff : IntervalIntegrable
          (fun t : ℝ ↦ ((⌊t⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral t) / t)
          volume 2 x := by
        have h1 := intervalIntegrable_primeCounting_div_self hx2
        have h2 := intervalIntegrable_logIntegral_div_self one_lt_two (one_lt_two.trans_le hx2)
        refine (h1.sub h2).congr fun t _ ↦ ?_
        ring
      have hint_rpow : IntervalIntegrable
          (fun t : ℝ ↦ C₁ * t ^ ((ε / 2 - 1 / 2 : ℝ))) volume 2 x :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C₁
      have hpt : ∀ t ∈ Set.Icc (2 : ℝ) x,
          |((⌊t⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral t) / t| ≤
            C₁ * t ^ ((ε / 2 - 1 / 2 : ℝ)) := by
        intro t ht
        have ht_pos : 0 < t := by linarith [ht.1]
        rw [abs_div, abs_of_pos ht_pos]
        calc |((⌊t⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral t)| / t
            ≤ (C₁ * t ^ ((1 / 2 : ℝ) + ε / 2)) / t :=
              div_le_div_of_nonneg_right (hbd t ht.1) ht_pos.le
          _ = C₁ * (t ^ ((1 / 2 : ℝ) + ε / 2) / t) := by ring
          _ = C₁ * t ^ ((ε / 2 - 1 / 2 : ℝ)) := by
              rw [← Real.rpow_sub_one ht_pos.ne']; congr 2; ring
      have hint_eval :
          ∫ t in (2 : ℝ)..x, t ^ ((ε / 2 - 1 / 2 : ℝ)) =
            (x ^ ((1 / 2 : ℝ) + ε / 2) - (2 : ℝ) ^ ((1 / 2 : ℝ) + ε / 2)) /
              ((1 / 2 : ℝ) + ε / 2) := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (2 : ℝ)) (b := x)
          (f := fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) + ε / 2) / ((1 / 2 : ℝ) + ε / 2))
          (f' := fun t : ℝ ↦ t ^ ((ε / 2 - 1 / 2 : ℝ)))
          (fun t ht ↦ by
            rw [Set.uIcc_of_le hx2] at ht
            have ht0 : t ≠ 0 := by linarith [ht.1]
            have hd := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ) + ε / 2) (x := t)
              (Or.inl ht0)).div_const ((1 / 2 : ℝ) + ε / 2)
            refine hd.congr_deriv ?_
            have hne : (1 / 2 : ℝ) + ε / 2 ≠ 0 := by positivity
            have hexp : (1 / 2 : ℝ) + ε / 2 - 1 = ε / 2 - 1 / 2 := by ring
            rw [hexp]
            field_simp [hne])
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
        simpa only [sub_div] using hftc
      have hx_rpow_mono : x ^ ((1 / 2 : ℝ) + ε / 2) ≤ x ^ ((1 / 2 : ℝ) + ε) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      calc |∫ t in (2 : ℝ)..x, ((⌊t⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral t) / t|
          ≤ ∫ t in (2 : ℝ)..x, |((⌊t⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral t) / t| :=
            intervalIntegral.abs_integral_le_integral_abs hx2
        _ ≤ ∫ t in (2 : ℝ)..x, C₁ * t ^ ((ε / 2 - 1 / 2 : ℝ)) :=
            intervalIntegral.integral_mono_on hx2 hint_diff.abs hint_rpow hpt
        _ = C₁ * ∫ t in (2 : ℝ)..x, t ^ ((ε / 2 - 1 / 2 : ℝ)) :=
            intervalIntegral.integral_const_mul _ _
        _ = C₁ * ((x ^ ((1 / 2 : ℝ) + ε / 2) - (2 : ℝ) ^ ((1 / 2 : ℝ) + ε / 2)) /
              ((1 / 2 : ℝ) + ε / 2)) := by rw [hint_eval]
        _ ≤ C₁ * (x ^ ((1 / 2 : ℝ) + ε / 2) / (1 / 2 : ℝ)) := by
            gcongr
            · linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((1 / 2 : ℝ) + ε / 2)]
            · linarith
        _ = (2 * C₁) * x ^ ((1 / 2 : ℝ) + ε / 2) := by ring
        _ ≤ (2 * C₁) * x ^ ((1 / 2 : ℝ) + ε) := by gcongr
    have htri : |Chebyshev.theta x - x| ≤
        |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x) * Real.log x| + |(2 : ℝ)| +
          |∫ t in (2 : ℝ)..x,
            ((⌊t⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral t) / t| := by
      rw [hid]
      exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    calc |Chebyshev.theta x - x|
        ≤ (2 * C₁ / ε) * x ^ ((1 / 2 : ℝ) + ε) + 2 * x ^ ((1 / 2 : ℝ) + ε) +
            (2 * C₁) * x ^ ((1 / 2 : ℝ) + ε) :=
          htri.trans (add_le_add (add_le_add hterm1 hterm2) hterm3)
      _ = (2 * C₁ / ε + 2 + 2 * C₁) * x ^ ((1 / 2 : ℝ) + ε) := by ring
      _ < C * x ^ ((1 / 2 : ℝ) + ε) := by
          have hpos_rpow : 0 < x ^ ((1 / 2 : ℝ) + ε) := by positivity
          dsimp only [C]
          nlinarith

/-! ### 2. Quantitative Schoenfeld `1 / (8π)` Bounds for an auxiliary scale -/

lemma le_hann_chebyshevPsi_mul_exp {L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    Chebyshev.psi x ≤
      ∫ u in (0 : ℝ)..L,
        Chebyshev.psi ((x * Real.exp L) * Real.exp (-u)) *
          ExplicitPrimeAbundancy.hannWeight L u := by
  have hy_pos : 0 < x * Real.exp L := mul_pos hx (Real.exp_pos L)
  rw [ExplicitPrimeAbundancy.hann_chebyshevPsi_eq_sum hL hy_pos,
    Chebyshev.psi_eq_sum_Icc, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le ⌊x⌋₊),
    ArithmeticFunction.map_zero, zero_add]
  have hfl_le : ⌊x⌋₊ ≤ ⌊x * Real.exp L⌋₊ :=
    Nat.floor_mono (le_mul_of_one_le_right hx.le (Real.one_le_exp hL.le))
  have hsub : Finset.Ioc 0 ⌊x⌋₊ ⊆ Finset.Ioc 0 ⌊x * Real.exp L⌋₊ :=
    Finset.Ioc_subset_Ioc_right hfl_le
  have hnonneg : ∀ n ∈ Finset.Ioc 0 ⌊x * Real.exp L⌋₊,
      n ∉ Finset.Ioc 0 ⌊x⌋₊ →
      0 ≤ ArithmeticFunction.vonMangoldt n *
        ExplicitPrimeAbundancy.hannRamp L (Real.log (x * Real.exp L / (n : ℝ))) :=
    fun n _ _ ↦ mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (ExplicitPrimeAbundancy.hannRamp_nonneg hL)
  refine (Finset.sum_le_sum (fun n hn ↦ ?_)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg)
  rw [Finset.mem_Ioc] at hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn.1
  have hn_le_x : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp hn.2
  have hlog_ge : L ≤ Real.log (x * Real.exp L / (n : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (x / (n : ℝ)) := Real.log_nonneg ((one_le_div hn_pos).mpr hn_le_x)
    have hrew : x * Real.exp L / (n : ℝ) = (x / (n : ℝ)) * Real.exp L := by ring
    rw [hrew, Real.log_mul (by positivity) (Real.exp_pos L).ne', Real.log_exp]
    linarith
  rw [ExplicitPrimeAbundancy.hannRamp_of_ge hL hlog_ge, mul_one]

private lemma zetaZeroPowSum_combined_le {x T' : ℝ} (hx : 750000 ≤ x)
    (hT' : Real.sqrt x ≤ T') :
    ExplicitPrimeAbundancy.zetaZeroPowSum 1 13 (Real.sqrt x) +
        ((Real.sqrt x) ^ 3 / (6 * Real.pi)) *
          ExplicitPrimeAbundancy.zetaZeroPowSum 4 (Real.sqrt x) T' ≤
      (Real.log x) ^ 2 / (16 * Real.pi) - (18 / 125 : ℝ) * Real.log x + 7 := by
  set c : ℝ := Real.sqrt x
  have hc_ge : 866 ≤ c := by
    have h1 := Real.sqrt_le_sqrt (by linarith : (866 : ℝ) ^ 2 ≤ x)
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hc_pos : 0 < c := by linarith
  have hx_pos : 0 < x := by linarith
  have hpow1 : ExplicitPrimeAbundancy.zetaZeroPowSum 1 13 c ≤
      (Real.log x) ^ 2 / (16 * Real.pi) -
        (Real.log (2 * Real.pi) / (4 * Real.pi)) * Real.log x + 6 := by
    have h1 := ExplicitPrimeAbundancy.zetaZeroPowSum_one_le (a := 13) (b := c)
      (by norm_num) (by linarith)
    have hlog_c : Real.log (c / (2 * Real.pi)) = Real.log x / 2 - Real.log (2 * Real.pi) := by
      rw [Real.log_div hc_pos.ne' (by positivity), show c = Real.sqrt x from rfl,
        Real.log_sqrt hx_pos.le]
    have hsq_exp : (Real.log (c / (2 * Real.pi))) ^ 2 / (4 * Real.pi) =
        (Real.log x) ^ 2 / (16 * Real.pi) -
          (Real.log (2 * Real.pi) / (4 * Real.pi)) * Real.log x +
          (Real.log (2 * Real.pi)) ^ 2 / (4 * Real.pi) := by
      rw [hlog_c]; field_simp [Real.pi_pos.ne']; ring
    have hdrop1 : 0 ≤ (Real.log (13 / (2 * Real.pi))) ^ 2 / (4 * Real.pi) := by positivity
    have hdrop2 : 0 ≤ 4 / c := by positivity
    have hconst1 : (Real.log (2 * Real.pi)) ^ 2 / (4 * Real.pi) ≤ 1/3 := by
      have hl2p_nn : 0 ≤ Real.log (2 * Real.pi) :=
        Real.log_nonneg (by linarith [Real.pi_gt_three])
      have hl2p_lt2 : Real.log (2 * Real.pi) < 2 :=
        ExplicitPrimeAbundancy.log_two_pi_lt.trans (by norm_num)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three]
    have hconst2 : 2 * (4 * Real.log 13 + 21) / 13 + 4 / 13 ≤ 11/2 := by
      linarith [ExplicitPrimeAbundancy.log_13_lt]
    have h4sub : 4 * (1 / (13 : ℝ) - 1 / c) = 4 / 13 - 4 / c := by ring
    rw [sub_div, hsq_exp, h4sub] at h1
    linarith
  have hpow4 : (c ^ 3 / (6 * Real.pi)) * ExplicitPrimeAbundancy.zetaZeroPowSum 4 c T' ≤
      (1 / (72 * Real.pi ^ 2)) * Real.log x + 1 := by
    have htail := ExplicitPrimeAbundancy.zetaZeroPowSum_four_tail_le (a := c) (b := T')
      (by linarith) hT'
    have hmul := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ c ^ 3 / (6 * Real.pi))
    have hrew : (c ^ 3 / (6 * Real.pi)) *
        ((3 * Real.log (c / (2 * Real.pi)) + 1) / (18 * Real.pi * c ^ 3) +
          (8 * Real.log c + 43) / c ^ 4) =
        (3 * Real.log (c / (2 * Real.pi)) + 1) / (108 * Real.pi ^ 2) +
          (8 * Real.log c + 43) / (6 * Real.pi * c) := by
      field_simp [Real.pi_pos.ne', hc_pos.ne']; ring
    rw [hrew] at hmul
    have hlog_c_le : Real.log (c / (2 * Real.pi)) ≤ Real.log x / 2 := by
      rw [Real.log_div hc_pos.ne' (by positivity), show c = Real.sqrt x from rfl,
        Real.log_sqrt hx_pos.le]
      linarith [Real.log_nonneg (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ 2 * Real.pi)]
    have ht1 : (3 * Real.log (c / (2 * Real.pi)) + 1) / (108 * Real.pi ^ 2) ≤
        (1 / (72 * Real.pi ^ 2)) * Real.log x + 1/2 := by
      have hden : (0 : ℝ) < 108 * Real.pi ^ 2 := by positivity
      have hsub : (3 * Real.log (c / (2 * Real.pi)) + 1) / (108 * Real.pi ^ 2) ≤
          (3 * (Real.log x / 2) + 1) / (108 * Real.pi ^ 2) :=
        div_le_div_of_nonneg_right (by linarith) hden.le
      have heq : (3 * (Real.log x / 2) + 1) / (108 * Real.pi ^ 2) =
          (1 / (72 * Real.pi ^ 2)) * Real.log x + 1 / (108 * Real.pi ^ 2) := by
        field_simp [Real.pi_pos.ne']; ring
      have hsmall : 1 / (108 * Real.pi ^ 2) ≤ 1/2 := by
        rw [div_le_iff₀ hden]; nlinarith [Real.pi_gt_three]
      linarith
    have ht2 : (8 * Real.log c + 43) / (6 * Real.pi * c) ≤ 1/2 := by
      have hlogc_lin : Real.log c ≤ c := by linarith [Real.log_le_sub_one_of_pos hc_pos]
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
    linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hcoeff_neg :
      -(Real.log (2 * Real.pi) / (4 * Real.pi)) + 1 / (72 * Real.pi ^ 2) ≤ -(18 / 125 : ℝ) := by
    have h1 : (73 / 500 : ℝ) ≤ Real.log (2 * Real.pi) / (4 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [ExplicitPrimeAbundancy.log_two_pi_gt, Real.pi_lt_d4]
    have h2 : 1 / (72 * Real.pi ^ 2) ≤ 1 / 648 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith [Real.pi_gt_three])
    linarith
  have hmul_log :
      (-(Real.log (2 * Real.pi) / (4 * Real.pi)) + 1 / (72 * Real.pi ^ 2)) * Real.log x ≤
        -(18 / 125 : ℝ) * Real.log x :=
    mul_le_mul_of_nonneg_right hcoeff_neg hlog_pos.le
  linarith

lemma zetaZeroSum_le_of_rh (hRH : RiemannHypothesis) (T : ℝ) {x y : ℝ}
    (hx : 750000 ≤ x) (hy : 0 < y) :
    ExplicitPrimeAbundancy.zetaZeroSum (4 * Real.pi / Real.sqrt x) y T ≤
      Real.sqrt y * ((Real.log x) ^ 2 / (16 * Real.pi) - (18 / 125 : ℝ) * Real.log x + 7) := by
  set c : ℝ := Real.sqrt x
  set L : ℝ := 4 * Real.pi / c
  have hc_ge : 866 ≤ c := by
    have h1 := Real.sqrt_le_sqrt (by linarith : (866 : ℝ) ^ 2 ≤ x)
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hc_pos : 0 < c := by linarith
  have hL_pos : 0 < L := by positivity
  set T' : ℝ := max c T
  have hstep0 : ExplicitPrimeAbundancy.zetaZeroSum L y T ≤
      ExplicitPrimeAbundancy.zetaZeroBandSum L y 13 T' :=
    ExplicitPrimeAbundancy.zetaZeroSum_le_bandSum hy (le_max_right c T)
      (le_trans (by linarith : (13 : ℝ) ≤ c) (le_max_left c T))
  have hsplit : ExplicitPrimeAbundancy.zetaZeroBandSum L y 13 T' =
      ExplicitPrimeAbundancy.zetaZeroBandSum L y 13 c +
        ExplicitPrimeAbundancy.zetaZeroBandSum L y c T' :=
    ExplicitPrimeAbundancy.zetaZeroBandSum_add (by norm_num) (by linarith) (le_max_left c T)
  have hband1 : ExplicitPrimeAbundancy.zetaZeroBandSum L y 13 c ≤
      Real.sqrt y * ExplicitPrimeAbundancy.zetaZeroPowSum 1 13 c := by
    refine ExplicitPrimeAbundancy.zetaZeroBandSum_le_powSum (by norm_num) fun ρ hρ _ _ ↦ ?_
    obtain ⟨hre0, hre1, hζ0⟩ :=
      ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero hρ
    rw [riemannHypothesis_iff_strip.mp hRH ρ hre0 hre1 hζ0, ← Real.sqrt_eq_rpow]
    have hdiv := ExplicitPrimeAbundancy.norm_hannLaplace_div_le_one_div_im hL_pos
      (by linarith) (by linarith)
    calc Real.sqrt y * ‖ExplicitPrimeAbundancy.hannLaplace L ρ / ρ‖
        ≤ Real.sqrt y * (1 / ρ.im) := mul_le_mul_of_nonneg_left hdiv (Real.sqrt_nonneg y)
      _ = Real.sqrt y / ρ.im ^ 1 := by rw [pow_one]; ring
  have hband2 : ExplicitPrimeAbundancy.zetaZeroBandSum L y c T' ≤
      (Real.sqrt y * (c ^ 3 / (6 * Real.pi))) *
        ExplicitPrimeAbundancy.zetaZeroPowSum 4 c T' := by
    have hω : 2 * Real.pi / L < c := by
      have heq : 2 * Real.pi / L = c / 2 := by
        dsimp only [L]; field_simp [Real.pi_pos.ne', hc_pos.ne']; ring
      linarith
    have hcoeff : (8 * Real.pi ^ 2 / L ^ 3) / (1 - (2 * Real.pi / (L * c)) ^ 2) =
        c ^ 3 / (6 * Real.pi) := by
      have hLc : L * c = 4 * Real.pi := by dsimp only [L]; field_simp [hc_pos.ne']
      rw [hLc, show 2 * Real.pi / (4 * Real.pi) = (1 / 2 : ℝ) by
        field_simp [Real.pi_pos.ne']; ring]
      dsimp only [L]; field_simp [Real.pi_pos.ne', hc_pos.ne']; ring
    refine ExplicitPrimeAbundancy.zetaZeroBandSum_le_powSum hc_pos.le fun ρ hρ h_im _ ↦ ?_
    obtain ⟨hre0, hre1, hζ0⟩ :=
      ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero hρ
    rw [riemannHypothesis_iff_strip.mp hRH ρ hre0 hre1 hζ0, ← Real.sqrt_eq_rpow]
    have hdec := ExplicitPrimeAbundancy.norm_hannLaplace_div_le_four_pow hL_pos hω
      (by linarith) h_im
    rw [hcoeff] at hdec
    calc Real.sqrt y * ‖ExplicitPrimeAbundancy.hannLaplace L ρ / ρ‖
        ≤ Real.sqrt y * ((c ^ 3 / (6 * Real.pi)) / ρ.im ^ 4) :=
          mul_le_mul_of_nonneg_left hdec (Real.sqrt_nonneg y)
      _ = (Real.sqrt y * (c ^ 3 / (6 * Real.pi))) / ρ.im ^ 4 := by ring
  calc ExplicitPrimeAbundancy.zetaZeroSum L y T
      ≤ ExplicitPrimeAbundancy.zetaZeroBandSum L y 13 c +
          ExplicitPrimeAbundancy.zetaZeroBandSum L y c T' := hstep0.trans_eq hsplit
    _ ≤ Real.sqrt y * ExplicitPrimeAbundancy.zetaZeroPowSum 1 13 c +
          Real.sqrt y * ((c ^ 3 / (6 * Real.pi)) *
            ExplicitPrimeAbundancy.zetaZeroPowSum 4 c T') := by linarith [hband1, hband2]
    _ = Real.sqrt y * (ExplicitPrimeAbundancy.zetaZeroPowSum 1 13 c +
          (c ^ 3 / (6 * Real.pi)) * ExplicitPrimeAbundancy.zetaZeroPowSum 4 c T') := by ring
    _ ≤ Real.sqrt y * ((Real.log x) ^ 2 / (16 * Real.pi) - (18 / 125 : ℝ) * Real.log x + 7) :=
        mul_le_mul_of_nonneg_left (zetaZeroPowSum_combined_le hx (le_max_left c T))
          (Real.sqrt_nonneg y)

lemma hannLeftLineBound_le_log_poly {x y : ℝ} (hx : 750000 ≤ x) (hxy : x ≤ y) :
    ExplicitPrimeAbundancy.hannLeftLineBound (4 * Real.pi / Real.sqrt x) y ≤
      (Real.log x) ^ 2 + 28 * Real.log x + 41 := by
  set c : ℝ := Real.sqrt x
  set L : ℝ := 4 * Real.pi / c
  have hc_ge : 866 ≤ c := by
    have h1 := Real.sqrt_le_sqrt (by linarith : (866 : ℝ) ^ 2 ≤ x)
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hc_pos : 0 < c := by linarith
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
  rw [ExplicitPrimeAbundancy.hannLeftLineBound_eq]
  have h4piL : 4 * Real.pi / L = c := by
    dsimp only [L]; field_simp [Real.pi_pos.ne', hc_pos.ne']
  have hinvL_nn : 0 ≤ 1 / L := by dsimp only [L]; positivity
  have hinvL : 1 / L ≤ c := by
    dsimp only [L]; rw [one_div_div]
    exact div_le_self hc_pos.le (by linarith [Real.pi_gt_three])
  rw [h4piL]
  have hc2_le_x : c + 2 ≤ x := by nlinarith [Real.sq_sqrt hx_pos.le]
  have hlog_c2 : Real.log (c + 2) ≤ Real.log x := Real.log_le_log (by linarith) hc2_le_x
  have hlog_c : Real.log c ≤ Real.log x := Real.log_le_log hc_pos (by linarith)
  have hlog_c_nn : 0 ≤ Real.log c := Real.log_nonneg (by linarith)
  have hlog_c2_nn : 0 ≤ Real.log (c + 2) := Real.log_nonneg (by linarith)
  have hlog_x_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hy_rpow_le : y ^ (-(1 / 2 : ℝ)) ≤ c⁻¹ := by
    rw [Real.rpow_neg hy_pos.le]
    refine inv_anti₀ hc_pos ?_
    rw [show c = x ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow x]
    exact Real.rpow_le_rpow hx_pos.le hxy (by norm_num)
  have hcinv_le1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hprod_log : (Real.log (c + 2) + 28) * Real.log c ≤ (Real.log x + 28) * Real.log x :=
    mul_le_mul (by linarith) hlog_c hlog_c_nn (by linarith)
  have hinner_nn : 0 ≤ 40 + (Real.log (c + 2) + 28) * Real.log c + 1 / L := by positivity
  calc y ^ (-(1 / 2 : ℝ)) * (40 + (Real.log (c + 2) + 28) * Real.log c + 1 / L)
      ≤ c⁻¹ * (40 + (Real.log x + 28) * Real.log x + c) :=
        mul_le_mul hy_rpow_le (by linarith) hinner_nn (by positivity)
    _ = c⁻¹ * (40 + (Real.log x + 28) * Real.log x) + 1 := by field_simp [hc_pos.ne']
    _ ≤ 1 * (40 + (Real.log x + 28) * Real.log x) + 1 := by gcongr
    _ = (Real.log x) ^ 2 + 28 * Real.log x + 41 := by ring

end MathPapers.VonKochPrimeError
