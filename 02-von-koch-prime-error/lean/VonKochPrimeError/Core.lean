module

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.NumberTheory.PrimeCounting.ModifiedMertens.SchoenfeldTheta
public import PaperLib.NumberTheory.RiemannHypothesis.VonKoch
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HannExplicitFormula
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSums
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp Prime-Counting Error Bounds under the Riemann Hypothesis

This module formalizes sharp conditional and equivalent prime-counting error bounds under the
Riemann Hypothesis (`RiemannHypothesis`) strictly using standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Unconditional Abel summation and transfer identities:**
   - `logIntegral_mul_log_sub_integral_eq`: exact identity
     `Li(x) * log x - ∫ t in 2..x, Li(t) / t = x - 2` for `x ≥ 2`;
   - `theta_sub_self_eq_primeCounting_sub_logIntegral`: exact reverse transfer relating
     `θ(x) - x` to `π(⌊x⌋₊) - Li(x)`;
   - `primeCounting_sub_logIntegral_eq_theta_sub_self`: exact forward transfer relating
     `π(⌊x⌋₊) - Li(x)` to `θ(x) - x`;
   - `exists_abs_theta_sub_lt_rpow_of_psi` and
     `exists_abs_theta_sub_lt_rpow_of_primeCounting_sub_logIntegral`: ε-power transfer
     from `ψ` and `π - Li` back to `θ`.
2. **Quantitative Schoenfeld `1 / (8π)` bounds with explicit secondary saving (`x ≥ exp 400`):**
   - `abs_psi_sub_self_lt_schoenfeld_with_saving_of_rh`,
     `abs_theta_sub_self_lt_schoenfeld_with_saving_of_rh`:
     `|ψ(x) - x|, |θ(x) - x| < √x (log x)^2 / (8π) - (1 / 8) √x log x`;
   - `abs_psi_sub_self_lt_sqrt_mul_log_sq_div_eight_pi_of_rh`,
     `abs_theta_sub_self_lt_sqrt_mul_log_sq_div_eight_pi_of_rh`.
3. **Sharp Schoenfeld `1 / (8π)` bounds for `π(⌊x⌋₊) - Li(x)` and `π(⌊x⌋₊) - li(x)` + `IsBigO`:**
   - `exists_abs_primeCounting_sub_logIntegral_lt_sqrt_mul_log_div_eight_pi_of_rh`;
   - `exists_abs_primeCounting_sub_pvLogIntegral_lt_sqrt_mul_log_div_eight_pi_of_rh`;
   - `isBigO_psi_sub_self_of_rh`, `isBigO_theta_sub_self_of_rh`,
     `isBigO_primeCounting_sub_logIntegral_of_rh`, `isBigO_primeCounting_sub_pvLogIntegral_of_rh`.
4. **Six complete equivalent characterizations of `RiemannHypothesis`:**
   - `riemannHypothesis_iff_forall_abs_psi_sub_lt_rpow`,
   - `riemannHypothesis_iff_exists_abs_psi_sub_lt_sqrt_mul_log_sq_div_eight_pi`,
   - `riemannHypothesis_iff_forall_abs_primeCounting_sub_logIntegral_le_rpow`,
   - `riemannHypothesis_iff_exists_abs_primeCounting_sub_logIntegral_lt_sqrt_mul_log_div_eight_pi`,
   - `riemannHypothesis_iff_forall_abs_primeCounting_sub_pvLogIntegral_le_rpow`,
   - `riemannHypothesis_iff_exists_abs_primeCounting_sub_pvLogIntegral_lt_sqrt_mul_log_div_eight_pi`.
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

private lemma logIntegral_mono {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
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

private lemma intervalIntegrable_theta_sub_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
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

/-! ### 2. Quantitative Schoenfeld `1 / (8π)` Bounds with `- (1 / 8) √x log x` Saving -/

private lemma exp_le_one_add_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + 2 * t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hmul : (1 - t) * Real.exp t ≤ 1 := by
    calc (1 - t) * Real.exp t ≤ Real.exp (-t) * Real.exp t :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith

private lemma le_hann_chebyshevPsi_mul_exp {L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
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
      (Real.log x) ^ 2 / (16 * Real.pi) - (1 / 8 : ℝ) * Real.log x + 9 := by
  set c : ℝ := Real.sqrt x
  have hc_ge : 866 ≤ c := by
    have h1 := Real.sqrt_le_sqrt (by linarith : (866 : ℝ) ^ 2 ≤ x)
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hc_pos : 0 < c := by linarith
  have hx_pos : 0 < x := by linarith
  have hpow1 : ExplicitPrimeAbundancy.zetaZeroPowSum 1 13 c ≤
      (Real.log x) ^ 2 / (16 * Real.pi) -
        (Real.log (2 * Real.pi) / (4 * Real.pi)) * Real.log x + 7 := by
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
    have hconst1 : (Real.log (2 * Real.pi)) ^ 2 / (4 * Real.pi) ≤ 1 := by
      have hl2p_nn : 0 ≤ Real.log (2 * Real.pi) :=
        Real.log_nonneg (by linarith [Real.pi_gt_three])
      have hl2p_lt2 : Real.log (2 * Real.pi) < 2 :=
        ExplicitPrimeAbundancy.log_two_pi_lt.trans (by norm_num)
      rw [div_le_one (by positivity)]
      nlinarith [Real.pi_gt_three]
    have hconst2 : 2 * (4 * Real.log 13 + 21) / 13 + 4 / 13 ≤ 6 := by
      linarith [ExplicitPrimeAbundancy.log_13_lt]
    have h4sub : 4 * (1 / (13 : ℝ) - 1 / c) = 4 / 13 - 4 / c := by ring
    rw [sub_div, hsq_exp, h4sub] at h1
    linarith
  have hpow4 : (c ^ 3 / (6 * Real.pi)) * ExplicitPrimeAbundancy.zetaZeroPowSum 4 c T' ≤
      (1 / (72 * Real.pi ^ 2)) * Real.log x + 2 := by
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
        (1 / (72 * Real.pi ^ 2)) * Real.log x + 1 := by
      have hden : (0 : ℝ) < 108 * Real.pi ^ 2 := by positivity
      have hsub : (3 * Real.log (c / (2 * Real.pi)) + 1) / (108 * Real.pi ^ 2) ≤
          (3 * (Real.log x / 2) + 1) / (108 * Real.pi ^ 2) :=
        div_le_div_of_nonneg_right (by linarith) hden.le
      have heq : (3 * (Real.log x / 2) + 1) / (108 * Real.pi ^ 2) =
          (1 / (72 * Real.pi ^ 2)) * Real.log x + 1 / (108 * Real.pi ^ 2) := by
        field_simp [Real.pi_pos.ne']; ring
      have hsmall : 1 / (108 * Real.pi ^ 2) ≤ 1 := by
        rw [div_le_one hden]; nlinarith [Real.pi_gt_three]
      linarith
    have ht2 : (8 * Real.log c + 43) / (6 * Real.pi * c) ≤ 1 := by
      have hlogc_lin : Real.log c ≤ c := by linarith [Real.log_le_sub_one_of_pos hc_pos]
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hcoeff_neg :
      -(Real.log (2 * Real.pi) / (4 * Real.pi)) + 1 / (72 * Real.pi ^ 2) ≤ -(1 / 8 : ℝ) := by
    have h1 : (1 / 7 : ℝ) ≤ Real.log (2 * Real.pi) / (4 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [ExplicitPrimeAbundancy.log_two_pi_gt, Real.pi_lt_d2]
    have h2 : 1 / (72 * Real.pi ^ 2) ≤ 1 / 648 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith [Real.pi_gt_three])
    linarith
  have hmul_log :
      (-(Real.log (2 * Real.pi) / (4 * Real.pi)) + 1 / (72 * Real.pi ^ 2)) * Real.log x ≤
        -(1 / 8 : ℝ) * Real.log x :=
    mul_le_mul_of_nonneg_right hcoeff_neg hlog_pos.le
  linarith

private lemma zetaZeroSum_le_of_rh (hRH : RiemannHypothesis) (T : ℝ) {x y : ℝ}
    (hx : 750000 ≤ x) (hy : 0 < y) :
    ExplicitPrimeAbundancy.zetaZeroSum (4 * Real.pi / Real.sqrt x) y T ≤
      Real.sqrt y * ((Real.log x) ^ 2 / (16 * Real.pi) - (1 / 8 : ℝ) * Real.log x + 9) := by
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
    _ ≤ Real.sqrt y * ((Real.log x) ^ 2 / (16 * Real.pi) - (1 / 8 : ℝ) * Real.log x + 9) :=
        mul_le_mul_of_nonneg_left (zetaZeroPowSum_combined_le hx (le_max_left c T))
          (Real.sqrt_nonneg y)

private lemma hannLeftLineBound_le_log_poly {x y : ℝ} (hx : 750000 ≤ x) (hxy : x ≤ y) :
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

private lemma lower_order_error_saving_lt_zero {u c : ℝ} (hu : 400 ≤ u)
    (hc : Real.exp (u / 2) = c) :
    -(1 / 8 : ℝ) * c * u + 44 * c + 2 * u ^ 2 + 28 * u + 405 < 0 := by
  have hu_pos : 0 < u / 2 := by linarith
  have hpow3 := Real.pow_div_factorial_le_exp (u / 2) hu_pos.le 3
  rw [hc, show (Nat.factorial 3 : ℝ) = 6 by norm_num] at hpow3
  have hc_pos : 0 < c := hc ▸ Real.exp_pos (u / 2)
  have hu3_le : u ^ 3 ≤ 48 * c := by
    have : (u / 2) ^ 3 = u ^ 3 / 8 := by ring
    rw [this] at hpow3
    linarith
  have hpoly_lt : 2 * u ^ 2 + 28 * u + 405 < 6 * c := by
    have hu2_pos : 0 < u ^ 2 := by positivity
    have h1 : 2 * u ^ 2 + 28 * u + 405 < 4 * u ^ 2 := by nlinarith only [hu]
    have h2 : 4 * u ^ 2 < 25 * u ^ 2 := by linarith
    have h3 : 25 * u ^ 2 < u ^ 3 / 8 := by
      have : u ^ 3 = u * u ^ 2 := by ring
      rw [this]
      nlinarith only [hu, hu2_pos]
    linarith
  have h50c : 50 * c ≤ (1 / 8 : ℝ) * c * u := by nlinarith only [hu, hc_pos]
  linarith

private lemma psi_sub_self_schoenfeld_raw (hRH : RiemannHypothesis) {x : ℝ} (hx : 750000 ≤ x) :
    x - Chebyshev.psi x ≤
        Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) - (1 / 4 : ℝ) * Real.sqrt x * Real.log x +
          25 * Real.sqrt x + (Real.log x) ^ 2 + 28 * Real.log x + 177 ∧
      Chebyshev.psi x - x ≤
        Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) - (1 / 4 : ℝ) * Real.sqrt x * Real.log x +
          44 * Real.sqrt x + 2 * (Real.log x) ^ 2 + 28 * Real.log x + 405 := by
  have hx_pos : 0 < x := by linarith
  have hx_ge1 : 1 ≤ x := by linarith
  have hc_ge : 866 ≤ Real.sqrt x := by
    have h1 := Real.sqrt_le_sqrt (by linarith : (866 : ℝ) ^ 2 ≤ x)
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hc_pos : 0 < Real.sqrt x := by linarith
  set L : ℝ := 4 * Real.pi / Real.sqrt x
  have hL_pos : 0 < L := by positivity
  have hL_le_half : L ≤ 1 / 2 := by
    dsimp only [L]; rw [div_le_iff₀ hc_pos]; linarith [Real.pi_lt_d2]
  have hL_le1 : L ≤ 1 := by linarith
  set Qx : ℝ := (Real.log x) ^ 2 / (16 * Real.pi) - (1 / 8 : ℝ) * Real.log x + 9
  have hQx_nn : 0 ≤ Qx := by
    dsimp only [Qx]
    have h1 : (Real.log x) ^ 2 / 64 ≤ (Real.log x) ^ 2 / (16 * Real.pi) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [Real.pi_lt_d2])
    have h2 : 0 ≤ (Real.log x) ^ 2 / 64 - (1 / 8 : ℝ) * Real.log x + 9 := by
      have : 0 ≤ (Real.log x / 8 - 1 / 2) ^ 2 := sq_nonneg _
      linarith
    linarith
  have hxL_eq : x * L = 4 * Real.pi * Real.sqrt x := by
    have hx_sq : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx_pos.le).symm
    calc x * L = (Real.sqrt x * Real.sqrt x) * (4 * Real.pi / Real.sqrt x) := by rw [← hx_sq]
      _ = 4 * Real.pi * Real.sqrt x := by field_simp [hc_pos.ne']
  have hpsi_lo := ExplicitPrimeAbundancy.hann_psi_lower_bound (L := L) (x := x)
    (B := Real.sqrt x * Qx) (B₁ := 1 / 2) hL_pos hL_le1 hx_ge1
    (fun T _ ↦ zetaZeroSum_le_of_rh hRH T hx hx_pos)
    (fun T _ ↦ ExplicitPrimeAbundancy.zetaZeroSum_one_one_le T)
  have hleft_x := hannLeftLineBound_le_log_poly hx le_rfl
  have hlo_err : x - Chebyshev.psi x ≤
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) -
        (1 / 4 : ℝ) * Real.sqrt x * Real.log x +
        25 * Real.sqrt x + (Real.log x) ^ 2 + 28 * Real.log x + 177 := by
    have hhalf_xL : x * (L / 2) ≤ 7 * Real.sqrt x := by
      have : x * (L / 2) = (2 * Real.pi) * Real.sqrt x := by linarith [hxL_eq]
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) hc_pos.le
    have h2B : 2 * (Real.sqrt x * Qx) =
        Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) -
          (1 / 4 : ℝ) * Real.sqrt x * Real.log x + 18 * Real.sqrt x := by
      dsimp only [Qx]; field_simp [Real.pi_pos.ne']; ring
    linarith [hpsi_lo, hleft_x, hhalf_xL, h2B]
  set y : ℝ := x * Real.exp L
  have hy_ge_x : x ≤ y := le_mul_of_one_le_right hx_pos.le (Real.one_le_exp hL_pos.le)
  have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hy_ge_x
  have hpsi_le_int := le_hann_chebyshevPsi_mul_exp hL_pos hx_pos
  have hexp_y := (abs_le.mp (ExplicitPrimeAbundancy.hann_explicit_formula_abs_le
    (L := L) (x := y) (B := Real.sqrt y * Qx) hL_pos hL_le1 (hx_ge1.trans hy_ge_x)
    (fun T _ ↦ zetaZeroSum_le_of_rh hRH T hx hy_pos))).2
  have hΦ1_le1 : (ExplicitPrimeAbundancy.hannLaplace L 1).re ≤ 1 :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
      (ExplicitPrimeAbundancy.norm_hannLaplace_le_of_re_nonneg hL_pos (by simp)))
  have hld0_le : -(logDeriv riemannZeta 0).re ≤ 136 := by
    have h0 := (abs_le.mp (ExplicitPrimeAbundancy.abs_logDeriv_riemannZeta_zero_re_le
      (B₁ := 1 / 2) (fun T _ ↦ ExplicitPrimeAbundancy.zetaZeroSum_one_one_le T))).1
    linarith
  have hy_sub_x : y - x ≤ 26 * Real.sqrt x := by
    have hexpL : Real.exp L ≤ 1 + 2 * L := exp_le_one_add_two_mul hL_pos.le hL_le_half
    have h1 : y - x ≤ 2 * (x * L) := by
      dsimp only [y]; linarith [mul_le_mul_of_nonneg_left hexpL hx_pos.le]
    rw [hxL_eq] at h1
    have h8pi : 8 * Real.pi ≤ 26 := by linarith [Real.pi_lt_d2]
    have h2 : 2 * (4 * Real.pi * Real.sqrt x) = (8 * Real.pi) * Real.sqrt x := by ring
    linarith [mul_le_mul_of_nonneg_right h8pi hc_pos.le]
  have hsqrty_le : Real.sqrt y ≤ Real.sqrt x + 4 * Real.pi := by
    have hsq_exp : Real.sqrt (Real.exp L) = Real.exp (L / 2) := by
      rw [show Real.exp L = (Real.exp (L / 2)) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring,
        Real.sqrt_sq (Real.exp_pos _).le]
    have hexp_half : Real.exp (L / 2) ≤ 1 + L := by
      linarith [exp_le_one_add_two_mul (by positivity : 0 ≤ L / 2) (by linarith : L / 2 ≤ 1 / 2)]
    calc Real.sqrt y = Real.sqrt x * Real.sqrt (Real.exp L) := Real.sqrt_mul hx_pos.le _
      _ = Real.sqrt x * Real.exp (L / 2) := by rw [hsq_exp]
      _ ≤ Real.sqrt x * (1 + L) := mul_le_mul_of_nonneg_left hexp_half hc_pos.le
      _ = Real.sqrt x + 4 * Real.pi := by dsimp only [L]; field_simp [hc_pos.ne']
  have hleft_y := hannLeftLineBound_le_log_poly hx hy_ge_x
  have hhi_err : Chebyshev.psi x - x ≤
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) -
        (1 / 4 : ℝ) * Real.sqrt x * Real.log x +
        44 * Real.sqrt x + 2 * (Real.log x) ^ 2 + 28 * Real.log x + 405 := by
    have hyΦ : y * (ExplicitPrimeAbundancy.hannLaplace L 1).re ≤ y :=
      mul_le_of_le_one_right hy_pos.le hΦ1_le1
    have h2By : 2 * (Real.sqrt y * Qx) ≤
        Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) -
          (1 / 4 : ℝ) * Real.sqrt x * Real.log x +
          18 * Real.sqrt x + (Real.log x) ^ 2 + 228 := by
      have hstep : 2 * (Real.sqrt y * Qx) ≤ 2 * ((Real.sqrt x + 4 * Real.pi) * Qx) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrty_le hQx_nn) (by norm_num)
      have hexp_alg : 2 * ((Real.sqrt x + 4 * Real.pi) * Qx) =
          Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) -
            (1 / 4 : ℝ) * Real.sqrt x * Real.log x + 18 * Real.sqrt x +
            (Real.log x) ^ 2 / 2 - Real.pi * Real.log x + 72 * Real.pi := by
        dsimp only [Qx]; field_simp [Real.pi_pos.ne']; ring
      have h72pi : 72 * Real.pi ≤ 228 := by linarith [Real.pi_lt_d2]
      have hpi_u : 0 ≤ Real.pi * Real.log x := mul_nonneg Real.pi_pos.le (Real.log_nonneg hx_ge1)
      have hsq_nn : 0 ≤ (Real.log x) ^ 2 := sq_nonneg _
      linarith
    linarith [hpsi_le_int, hexp_y, hyΦ, hld0_le, hy_sub_x, hleft_y, h2By]
  exact ⟨hlo_err, hhi_err⟩

private lemma exp_400_ge_750000 {x : ℝ} (hx : Real.exp 400 ≤ x) : 750000 ≤ x := by
  have h15 : (3600000 : ℝ) < Real.exp (152 / 10 : ℝ) := ExplicitPrimeAbundancy.exp_15_2_gt
  have hexp_le : Real.exp (152 / 10 : ℝ) ≤ Real.exp 400 := Real.exp_le_exp.mpr (by norm_num)
  linarith

/-- Quantitative Schoenfeld bound for `Chebyshev.psi` with explicit secondary saving
`-(1 / 8) * √x * log x` for all `x ≥ exp 400` under `RiemannHypothesis`. -/
theorem abs_psi_sub_self_lt_schoenfeld_with_saving_of_rh (hRH : RiemannHypothesis) {x : ℝ}
    (hx : Real.exp 400 ≤ x) :
    |Chebyshev.psi x - x| <
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) - (1 / 8 : ℝ) * Real.sqrt x * Real.log x := by
  have hx_750 := exp_400_ge_750000 hx
  have hx_pos : 0 < x := by linarith
  have hu_ge400 : 400 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
  obtain ⟨hlo, hhi⟩ := psi_sub_self_schoenfeld_raw hRH hx_750
  have hdom := lower_order_error_saving_lt_zero (c := Real.sqrt x) hu_ge400 (by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]; congr 1; ring)
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsq_nn : 0 ≤ (Real.log x) ^ 2 := sq_nonneg _
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Quantitative Schoenfeld bound for `Chebyshev.theta` with explicit secondary saving
`-(1 / 8) * √x * log x` for all `x ≥ exp 400` under `RiemannHypothesis`. -/
theorem abs_theta_sub_self_lt_schoenfeld_with_saving_of_rh (hRH : RiemannHypothesis) {x : ℝ}
    (hx : Real.exp 400 ≤ x) :
    |Chebyshev.theta x - x| <
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) - (1 / 8 : ℝ) * Real.sqrt x * Real.log x := by
  have hx_750 := exp_400_ge_750000 hx
  have hx_pos : 0 < x := by linarith
  have hu_ge400 : 400 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
  obtain ⟨hlo, hhi⟩ := psi_sub_self_schoenfeld_raw hRH hx_750
  have hdiff := ExplicitPrimeAbundancy.psi_sub_theta_le_two_point_two_sqrt hx_750
  have htheta_le := Chebyshev.theta_le_psi x
  have hdom := lower_order_error_saving_lt_zero (c := Real.sqrt x) hu_ge400 (by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]; congr 1; ring)
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsq_nn : 0 ≤ (Real.log x) ^ 2 := sq_nonneg _
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Sharp Schoenfeld bound `|ψ(x) - x| < √x (log x)^2 / (8π)` for `x ≥ exp 400` under
`RiemannHypothesis`. -/
theorem abs_psi_sub_self_lt_sqrt_mul_log_sq_div_eight_pi_of_rh (hRH : RiemannHypothesis) {x : ℝ}
    (hx : Real.exp 400 ≤ x) :
    |Chebyshev.psi x - x| < Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) := by
  have hx_750 := exp_400_ge_750000 hx
  have hsaving := abs_psi_sub_self_lt_schoenfeld_with_saving_of_rh hRH hx
  have hpos : 0 < (1 / 8 : ℝ) * Real.sqrt x * Real.log x := by
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    positivity
  linarith

/-- Sharp Schoenfeld bound `|θ(x) - x| < √x (log x)^2 / (8π)` for `x ≥ exp 400` under
`RiemannHypothesis`. -/
theorem abs_theta_sub_self_lt_sqrt_mul_log_sq_div_eight_pi_of_rh (hRH : RiemannHypothesis) {x : ℝ}
    (hx : Real.exp 400 ≤ x) :
    |Chebyshev.theta x - x| < Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) := by
  have hx_750 := exp_400_ge_750000 hx
  have hsaving := abs_theta_sub_self_lt_schoenfeld_with_saving_of_rh hRH hx
  have hpos : 0 < (1 / 8 : ℝ) * Real.sqrt x * Real.log x := by
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    positivity
  linarith

/-! ### 3. Sharp Schoenfeld `1 / (8π)` Bounds for `π(⌊x⌋₊) - Li(x)` and `π(⌊x⌋₊) - li(x)` -/

private lemma exists_abs_primeCounting_sub_logIntegral_add_const_lt_of_rh
    (hRH : RiemannHypothesis) {E : ℝ} (hE : 0 ≤ E) :
    ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ < x →
      |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| + E <
        Real.sqrt x * Real.log x / (8 * Real.pi) := by
  set X_c : ℝ := Real.exp 400
  have hXc_750 : 750000 ≤ X_c := exp_400_ge_750000 le_rfl
  have hXc_gt2 : (2 : ℝ) < X_c := by linarith
  set f : ℝ → ℝ := fun t ↦ (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)
  set K : ℝ := 2 / Real.log 2 + (∫ t in (2 : ℝ)..X_c, |f t|) + E
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hint_init : IntervalIntegrable (fun t ↦ |f t|) volume 2 X_c :=
    (intervalIntegrable_theta_sub_div_mul_log_sq hXc_gt2.le).abs
  have hK_int_nn : 0 ≤ ∫ t in (2 : ℝ)..X_c, |f t| :=
    intervalIntegral.integral_nonneg hXc_gt2.le fun _ _ ↦ abs_nonneg _
  have hK_nn : 0 ≤ K := by positivity
  set X₀ : ℝ := max X_c ((24 * K + 1) ^ 2)
  have hX₀_pos : 0 < X₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨X₀, hX₀_pos, fun x hx ↦ ?_⟩
  have hXc_lt_x : X_c < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqrt_x_gt : 24 * K + 1 < Real.sqrt x := by
    have hsq_lt : (24 * K + 1) ^ 2 < x := lt_of_le_of_lt (le_max_right _ _) hx
    have hsqrt_lt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    rwa [Real.sqrt_sq (by linarith)] at hsqrt_lt
  have hid := primeCounting_sub_logIntegral_eq_theta_sub_self hx2
  have hterm1 : |(Chebyshev.theta x - x) / Real.log x| <
      Real.sqrt x * Real.log x / (8 * Real.pi) - (1 / 8 : ℝ) * Real.sqrt x := by
    have hsav := abs_theta_sub_self_lt_schoenfeld_with_saving_of_rh hRH hXc_lt_x.le
    rw [abs_div, abs_of_pos hlogx_pos]
    calc |Chebyshev.theta x - x| / Real.log x
        < (Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) -
            (1 / 8 : ℝ) * Real.sqrt x * Real.log x) / Real.log x :=
          div_lt_div_of_pos_right hsav hlogx_pos
      _ = Real.sqrt x * Real.log x / (8 * Real.pi) - (1 / 8 : ℝ) * Real.sqrt x := by
          field_simp [hlogx_pos.ne']
  have hint_2x : IntervalIntegrable f volume 2 x :=
    intervalIntegrable_theta_sub_div_mul_log_sq hx2
  have hint_2Xc : IntervalIntegrable f volume 2 X_c :=
    intervalIntegrable_theta_sub_div_mul_log_sq hXc_gt2.le
  have hint_Xcx : IntervalIntegrable f volume X_c x := by
    have hsub : Set.uIcc X_c x ⊆ Set.uIcc (2 : ℝ) x := by
      rw [Set.uIcc_of_le hXc_lt_x.le, Set.uIcc_of_le hx2]
      exact Set.Icc_subset_Icc_left hXc_gt2.le
    exact hint_2x.mono_set hsub
  have hint_split : ∫ t in (2 : ℝ)..x, f t =
      (∫ t in (2 : ℝ)..X_c, f t) + ∫ t in X_c..x, f t :=
    (intervalIntegral.integral_add_adjacent_intervals hint_2Xc hint_Xcx).symm
  have htail : |∫ t in X_c..x, f t| ≤ Real.sqrt x / (4 * Real.pi) := by
    have hint_rpow :
        IntervalIntegrable (fun t : ℝ ↦ (1 / (8 * Real.pi)) * t ^ (-(1 / 2 : ℝ))) volume X_c x :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
    have hpt : ∀ t ∈ Set.Icc X_c x, |f t| ≤ (1 / (8 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have hbd_t := abs_theta_sub_self_lt_sqrt_mul_log_sq_div_eight_pi_of_rh hRH ht.1
      dsimp only [f]
      rw [abs_div, abs_of_pos (mul_pos ht_pos (pow_pos hlogt_pos 2))]
      calc |Chebyshev.theta t - t| / (t * (Real.log t) ^ 2)
          ≤ (Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi)) / (t * (Real.log t) ^ 2) :=
            div_le_div_of_nonneg_right hbd_t.le (by positivity)
        _ = (1 / (8 * Real.pi)) * (t ^ (1 / 2 : ℝ) / t) := by
            rw [Real.sqrt_eq_rpow]
            field_simp [ht_pos.ne', hlogt_pos.ne', Real.pi_pos.ne']
        _ = (1 / (8 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_sub_one ht_pos.ne']
            congr 2
            norm_num
    have hint_eval :
        ∫ t in X_c..x, t ^ (-(1 / 2 : ℝ)) =
          2 * (x ^ (1 / 2 : ℝ) - X_c ^ (1 / 2 : ℝ)) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := X_c) (b := x)
        (f := fun t : ℝ ↦ 2 * t ^ (1 / 2 : ℝ))
        (f' := fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)))
        (fun t ht ↦ by
          rw [Set.uIcc_of_le hXc_lt_x.le] at ht
          have ht0 : t ≠ 0 := by linarith [ht.1]
          have hd := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (x := t)
            (Or.inl ht0)).const_mul 2
          refine hd.congr_deriv ?_
          rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
          ring)
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
      simpa only [mul_sub] using hftc
    calc |∫ t in X_c..x, f t|
        ≤ ∫ t in X_c..x, |f t| := intervalIntegral.abs_integral_le_integral_abs hXc_lt_x.le
      _ ≤ ∫ t in X_c..x, (1 / (8 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) :=
          intervalIntegral.integral_mono_on hXc_lt_x.le hint_Xcx.abs hint_rpow hpt
      _ = (1 / (8 * Real.pi)) * ∫ t in X_c..x, t ^ (-(1 / 2 : ℝ)) :=
          intervalIntegral.integral_const_mul _ _
      _ = (1 / (4 * Real.pi)) * (Real.sqrt x - Real.sqrt X_c) := by
          rw [hint_eval, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]; ring
      _ ≤ Real.sqrt x / (4 * Real.pi) := by
          have hsqXc_nn : 0 ≤ Real.sqrt X_c := Real.sqrt_nonneg X_c
          have : (1 / (4 * Real.pi)) * (Real.sqrt x - Real.sqrt X_c) ≤
              (1 / (4 * Real.pi)) * Real.sqrt x := by gcongr; linarith
          linarith [show (1 / (4 * Real.pi)) * Real.sqrt x = Real.sqrt x / (4 * Real.pi) by ring]
  have hhead_int : |∫ t in (2 : ℝ)..X_c, f t| ≤ ∫ t in (2 : ℝ)..X_c, |f t| :=
    intervalIntegral.abs_integral_le_integral_abs hXc_gt2.le
  have htri_pi :
      |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| ≤
        |(Chebyshev.theta x - x) / Real.log x| + (2 / Real.log 2) +
          (∫ t in (2 : ℝ)..X_c, |f t|) + |∫ t in X_c..x, f t| := by
    have hid' : (⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x =
        (Chebyshev.theta x - x) / Real.log x + 2 / Real.log 2 +
          ((∫ t in (2 : ℝ)..X_c, f t) + ∫ t in X_c..x, f t) := by
      rw [hid, ← hint_split]
    rw [hid']
    have h1 := abs_add_le ((Chebyshev.theta x - x) / Real.log x + 2 / Real.log 2)
      ((∫ t in (2 : ℝ)..X_c, f t) + ∫ t in X_c..x, f t)
    have h2 := abs_add_le ((Chebyshev.theta x - x) / Real.log x) (2 / Real.log 2)
    have h3 := abs_add_le (∫ t in (2 : ℝ)..X_c, f t) (∫ t in X_c..x, f t)
    rw [abs_of_pos (div_pos (by norm_num) hlog2_pos)] at h2
    linarith
  have hpi_saving : Real.sqrt x / (4 * Real.pi) - (1 / 8 : ℝ) * Real.sqrt x <
      -(1 / 24 : ℝ) * Real.sqrt x := by
    have h12 : (12 : ℝ) < 4 * Real.pi := by linarith [Real.pi_gt_three]
    have hinv : 1 / (4 * Real.pi) < 1 / 12 :=
      div_lt_div_of_pos_left zero_lt_one (by norm_num) h12
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hmul : Real.sqrt x * (1 / (4 * Real.pi)) < Real.sqrt x * (1 / 12) :=
      mul_lt_mul_of_pos_left hinv hsqrt_pos
    linarith [show Real.sqrt x * (1 / (4 * Real.pi)) = Real.sqrt x / (4 * Real.pi) by ring]
  have hK_lt : K < (1 / 24 : ℝ) * Real.sqrt x := by linarith
  linarith

/-- Sharp Schoenfeld bound for `π(⌊x⌋₊) - Li(x)`: under `RiemannHypothesis`, there exists `X₀ > 0`
such that `|π(⌊x⌋₊) - Li(x)| < √x log x / (8π)` for all `x > X₀`. -/
theorem exists_abs_primeCounting_sub_logIntegral_lt_sqrt_mul_log_div_eight_pi_of_rh
    (hRH : RiemannHypothesis) :
    ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ < x →
      |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| <
        Real.sqrt x * Real.log x / (8 * Real.pi) := by
  obtain ⟨X₀, hX₀, hbd⟩ :=
    exists_abs_primeCounting_sub_logIntegral_add_const_lt_of_rh hRH (E := 0) le_rfl
  refine ⟨X₀, hX₀, fun x hx ↦ ?_⟩
  simpa using hbd x hx

/-- Sharp Schoenfeld bound for `π(⌊x⌋₊) - li(x)`: under `RiemannHypothesis`, there exists `X₀ > 0`
such that `|π(⌊x⌋₊) - li(x)| < √x log x / (8π)` for all `x > X₀`. -/
theorem exists_abs_primeCounting_sub_pvLogIntegral_lt_sqrt_mul_log_div_eight_pi_of_rh
    (hRH : RiemannHypothesis) :
    ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ < x →
      |((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x)| <
        Real.sqrt x * Real.log x / (8 * Real.pi) := by
  obtain ⟨X₀, hX₀, hbd⟩ :=
    exists_abs_primeCounting_sub_logIntegral_add_const_lt_of_rh hRH (E := |Real.pvLogIntegral 2|)
      (abs_nonneg _)
  refine ⟨max X₀ 2, lt_of_lt_of_le hX₀ (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx1 : 1 < x := by linarith [le_max_right X₀ (2 : ℝ)]
  have hxX₀ : X₀ < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hid : (⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x =
      ((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x) - Real.pvLogIntegral 2 := by
    linarith [Real.pvLogIntegral_sub_logIntegral_eq hx1]
  have htri : |((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x)| ≤
      |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| + |Real.pvLogIntegral 2| := by
    rw [hid]
    exact abs_sub _ _
  exact htri.trans_lt (hbd x hxX₀)

/-- Von Koch's `O(√x (log x)^2)` asymptotic error bound for `Chebyshev.psi` under
`RiemannHypothesis`. -/
theorem isBigO_psi_sub_self_of_rh (hRH : RiemannHypothesis) :
    (fun x : ℝ ↦ Chebyshev.psi x - x) =O[atTop] fun x : ℝ ↦ Real.sqrt x * (Real.log x) ^ 2 :=
  hRH.isBigO_psi_sub_self_sqrt_mul_log_sq

/-- Von Koch's `O(√x (log x)^2)` asymptotic error bound for `Chebyshev.theta` under
`RiemannHypothesis`. -/
theorem isBigO_theta_sub_self_of_rh (hRH : RiemannHypothesis) :
    (fun x : ℝ ↦ Chebyshev.theta x - x) =O[atTop] fun x : ℝ ↦ Real.sqrt x * (Real.log x) ^ 2 :=
  hRH.isBigO_theta_sub_self_sqrt_mul_log_sq

/-- Von Koch's `O(√x log x)` asymptotic error bound for `π(⌊x⌋₊) - Li(x)` under
`RiemannHypothesis`. -/
theorem isBigO_primeCounting_sub_logIntegral_of_rh (hRH : RiemannHypothesis) :
    (fun x : ℝ ↦ (⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x) =O[atTop]
      fun x : ℝ ↦ Real.sqrt x * Real.log x :=
  hRH.isBigO_primeCounting_sub_logIntegral_sqrt_mul_log

/-- Von Koch's `O(√x log x)` asymptotic error bound for `π(⌊x⌋₊) - li(x)` under
`RiemannHypothesis`. -/
theorem isBigO_primeCounting_sub_pvLogIntegral_of_rh (hRH : RiemannHypothesis) :
    (fun x : ℝ ↦ (⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x) =O[atTop]
      fun x : ℝ ↦ Real.sqrt x * Real.log x :=
  hRH.isBigO_primeCounting_sub_pvLogIntegral_sqrt_mul_log

/-! ### 4. Six Equivalent Characterizations of the Riemann Hypothesis -/

private lemma forall_abs_psi_sub_lt_rpow_of_exists_eight_pi
    (h : ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |Chebyshev.psi x - x| < Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x →
      |Chebyshev.psi x - x| < C * x ^ ((1 / 2 : ℝ) + ε) := by
  obtain ⟨X₀, hX₀, hbd⟩ := h
  intro ε hε
  set X₁ : ℝ := max X₀ 1
  set C : ℝ := max (1 / (2 * Real.pi * ε ^ 2)) (Chebyshev.psi X₁ + X₁ + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun x hx1 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  rcases lt_or_ge X₁ x with hbig | hsmall
  · have hmain := hbd x (le_trans (le_max_left _ _) hbig.le)
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    have hlog_rpow : Real.log x ≤ (2 / ε) * x ^ (ε / 2) := by
      calc Real.log x ≤ x ^ (ε / 2) / (ε / 2) := Real.log_le_rpow_div hx_pos.le (half_pos hε)
        _ = (2 / ε) * x ^ (ε / 2) := by field_simp [hε.ne']
    have hlog_sq : (Real.log x) ^ 2 ≤ (4 / ε ^ 2) * x ^ ε := by
      have hsq : (Real.log x) ^ 2 ≤ ((2 / ε) * x ^ (ε / 2)) ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog_rpow 2
      have hrp : (x ^ (ε / 2)) ^ 2 = x ^ ε := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; push_cast; ring
      calc (Real.log x) ^ 2 ≤ (2 / ε) ^ 2 * (x ^ (ε / 2)) ^ 2 := by linarith
        _ = (4 / ε ^ 2) * x ^ ε := by rw [hrp]; ring
    have hsqrt_rpow : Real.sqrt x * x ^ ε = x ^ ((1 / 2 : ℝ) + ε) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]
    calc |Chebyshev.psi x - x|
        < Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) := hmain
      _ ≤ Real.sqrt x * ((4 / ε ^ 2) * x ^ ε) / (8 * Real.pi) := by gcongr
      _ = (1 / (2 * Real.pi * ε ^ 2)) * (Real.sqrt x * x ^ ε) := by
          field_simp [Real.pi_pos.ne', hε.ne']; ring
      _ = (1 / (2 * Real.pi * ε ^ 2)) * x ^ ((1 / 2 : ℝ) + ε) := by rw [hsqrt_rpow]
      _ ≤ C * x ^ ((1 / 2 : ℝ) + ε) := by gcongr; exact le_max_left _ _
  · have hpsi_nn : 0 ≤ Chebyshev.psi x := Chebyshev.psi_nonneg x
    have hpsi_le : Chebyshev.psi x ≤ Chebyshev.psi X₁ := Chebyshev.psi_mono hsmall
    have habs_le : |Chebyshev.psi x - x| ≤ Chebyshev.psi X₁ + X₁ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hrpow_ge1 : 1 ≤ x ^ ((1 / 2 : ℝ) + ε) := Real.one_le_rpow hx1.le (by positivity)
    calc |Chebyshev.psi x - x|
        ≤ Chebyshev.psi X₁ + X₁ := habs_le
      _ < Chebyshev.psi X₁ + X₁ + 1 := by linarith
      _ ≤ C := le_max_right _ _
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * x ^ ((1 / 2 : ℝ) + ε) := mul_le_mul_of_nonneg_left hrpow_ge1 hC_pos.le

/-- Characterization 1: `RiemannHypothesis` holds iff `|ψ(x) - x| < C x^(1/2 + ε)` for every
`ε > 0`. -/
theorem riemannHypothesis_iff_forall_abs_psi_sub_lt_rpow :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x →
        |Chebyshev.psi x - x| < C * x ^ ((1 / 2 : ℝ) + ε) :=
  ⟨fun hRH ↦ forall_abs_psi_sub_lt_rpow_of_exists_eight_pi
      ⟨Real.exp 400, Real.exp_pos 400,
        fun _ hx ↦ abs_psi_sub_self_lt_sqrt_mul_log_sq_div_eight_pi_of_rh hRH hx⟩,
    fun hpsi ↦ PaperLib.Chebyshev.riemannHypothesis_iff_forall_abs_theta_sub_lt_rpow.mpr
      (exists_abs_theta_sub_lt_rpow_of_psi hpsi)⟩

/-- Characterization 2: `RiemannHypothesis` holds iff there exists `X₀ > 0` such that
`|ψ(x) - x| < √x (log x)^2 / (8π)` for all `x > X₀`. -/
theorem riemannHypothesis_iff_exists_abs_psi_sub_lt_sqrt_mul_log_sq_div_eight_pi :
    RiemannHypothesis ↔
      ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ < x →
        |Chebyshev.psi x - x| < Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) :=
  ⟨fun hRH ↦ ⟨Real.exp 400, Real.exp_pos 400,
      fun _ hx ↦ abs_psi_sub_self_lt_sqrt_mul_log_sq_div_eight_pi_of_rh hRH hx.le⟩,
    fun ⟨X₀, hX₀, hbd⟩ ↦ riemannHypothesis_iff_forall_abs_psi_sub_lt_rpow.mpr
      (forall_abs_psi_sub_lt_rpow_of_exists_eight_pi
        ⟨X₀ + 1, by linarith, fun x hx ↦ hbd x (by linarith)⟩)⟩

/-- Characterization 3: `RiemannHypothesis` holds iff `|π(⌊x⌋₊) - Li(x)| ≤ C x^(1/2 + ε)` on
`[2, ∞)` for every `ε > 0`. -/
theorem riemannHypothesis_iff_forall_abs_primeCounting_sub_logIntegral_le_rpow :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
        |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| ≤ C * x ^ ((1 / 2 : ℝ) + ε) := by
  constructor
  · intro hRH ε hε
    obtain ⟨C₁, hC₁, hbd⟩ := hRH.exists_abs_primeCounting_sub_logIntegral_le_sqrt_mul_log
    refine ⟨C₁ / ε, by positivity, fun x hx2 ↦ ?_⟩
    have hx_pos : 0 < x := by linarith
    have hlog_le : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx_pos.le hε
    calc |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)|
        ≤ C₁ * Real.sqrt x * Real.log x := hbd x hx2
      _ ≤ C₁ * x ^ (1 / 2 : ℝ) * (x ^ ε / ε) := by
          rw [Real.sqrt_eq_rpow]
          gcongr
      _ = (C₁ / ε) * (x ^ (1 / 2 : ℝ) * x ^ ε) := by ring
      _ = (C₁ / ε) * x ^ ((1 / 2 : ℝ) + ε) := by rw [← Real.rpow_add hx_pos]
  · intro hpi
    exact PaperLib.Chebyshev.riemannHypothesis_iff_forall_abs_theta_sub_lt_rpow.mpr
      (exists_abs_theta_sub_lt_rpow_of_primeCounting_sub_logIntegral hpi)

/-- Characterization 4: `RiemannHypothesis` holds iff there exists `X₀ > 0` such that
`|π(⌊x⌋₊) - Li(x)| < √x log x / (8π)` for all `x > X₀`. -/
theorem riemannHypothesis_iff_exists_abs_primeCounting_sub_logIntegral_lt_sqrt_mul_log_div_eight_pi :
    RiemannHypothesis ↔
      ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ < x →
        |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| <
          Real.sqrt x * Real.log x / (8 * Real.pi) := by
  refine ⟨exists_abs_primeCounting_sub_logIntegral_lt_sqrt_mul_log_div_eight_pi_of_rh, ?_⟩
  intro ⟨X₀, _, hbd⟩
  refine riemannHypothesis_iff_forall_abs_primeCounting_sub_logIntegral_le_rpow.mpr fun ε hε ↦ ?_
  set X₁ : ℝ := max X₀ 2
  set K : ℝ := (⌊X₁⌋₊.primeCounting : ℝ) + TauCeti.Real.logIntegral X₁ + 1
  have hX₁_ge2 : 2 ≤ X₁ := le_max_right _ _
  have hK_pos : 0 < K := by
    have hli_nn := TauCeti.Real.logIntegral_nonneg hX₁_ge2
    positivity
  set C : ℝ := max (1 / (8 * Real.pi * ε)) K
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun x hx2 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  rcases lt_or_ge X₁ x with hbig | hsmall
  · have hmain := hbd x (lt_of_le_of_lt (le_max_left _ _) hbig)
    have hlog_le : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx_pos.le hε
    calc |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)|
        ≤ Real.sqrt x * Real.log x / (8 * Real.pi) := hmain.le
      _ ≤ x ^ (1 / 2 : ℝ) * (x ^ ε / ε) / (8 * Real.pi) := by
          rw [Real.sqrt_eq_rpow]
          gcongr
      _ = (1 / (8 * Real.pi * ε)) * (x ^ (1 / 2 : ℝ) * x ^ ε) := by
          field_simp [Real.pi_pos.ne', hε.ne']
      _ = (1 / (8 * Real.pi * ε)) * x ^ ((1 / 2 : ℝ) + ε) := by rw [← Real.rpow_add hx_pos]
      _ ≤ C * x ^ ((1 / 2 : ℝ) + ε) := by gcongr; exact le_max_left _ _
  · have hpi_le : (⌊x⌋₊.primeCounting : ℝ) ≤ (⌊X₁⌋₊.primeCounting : ℝ) :=
      Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono hsmall))
    have hli_le : TauCeti.Real.logIntegral x ≤ TauCeti.Real.logIntegral X₁ :=
      logIntegral_mono hx2 hsmall
    have hli_nn : 0 ≤ TauCeti.Real.logIntegral x := TauCeti.Real.logIntegral_nonneg hx2
    have habs : |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| ≤ K := by
      rw [abs_le]
      have hX₁_li_nn : 0 ≤ TauCeti.Real.logIntegral X₁ := TauCeti.Real.logIntegral_nonneg hX₁_ge2
      constructor <;> dsimp only [K] <;> linarith [Nat.cast_nonneg (α := ℝ) ⌊x⌋₊.primeCounting]
    have hrpow_ge1 : 1 ≤ x ^ ((1 / 2 : ℝ) + ε) :=
      Real.one_le_rpow (by linarith) (by positivity)
    calc |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)|
        ≤ K := habs
      _ ≤ C := le_max_right _ _
      _ = C * 1 := (mul_one _).symm
      _ ≤ C * x ^ ((1 / 2 : ℝ) + ε) := mul_le_mul_of_nonneg_left hrpow_ge1 hC_pos.le

/-- Characterization 5: `RiemannHypothesis` holds iff `|π(⌊x⌋₊) - li(x)| ≤ C x^(1/2 + ε)` on
`[2, ∞)` for every `ε > 0`. -/
theorem riemannHypothesis_iff_forall_abs_primeCounting_sub_pvLogIntegral_le_rpow :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
        |((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x)| ≤ C * x ^ ((1 / 2 : ℝ) + ε) := by
  constructor
  · intro hRH ε hε
    obtain ⟨C₁, hC₁, hbd⟩ := hRH.exists_abs_primeCounting_sub_pvLogIntegral_le_sqrt_mul_log
    refine ⟨C₁ / ε, by positivity, fun x hx2 ↦ ?_⟩
    have hx_pos : 0 < x := by linarith
    have hlog_le : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx_pos.le hε
    calc |((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x)|
        ≤ C₁ * Real.sqrt x * Real.log x := hbd x hx2
      _ ≤ C₁ * x ^ (1 / 2 : ℝ) * (x ^ ε / ε) := by
          rw [Real.sqrt_eq_rpow]
          gcongr
      _ = (C₁ / ε) * (x ^ (1 / 2 : ℝ) * x ^ ε) := by ring
      _ = (C₁ / ε) * x ^ ((1 / 2 : ℝ) + ε) := by rw [← Real.rpow_add hx_pos]
  · intro hpv
    refine riemannHypothesis_iff_forall_abs_primeCounting_sub_logIntegral_le_rpow.mpr fun ε hε ↦ ?_
    obtain ⟨C₁, hC₁, hbd⟩ := hpv ε hε
    refine ⟨C₁ + |Real.pvLogIntegral 2|, by positivity, fun x hx2 ↦ ?_⟩
    have hid : (⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x =
        ((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x) + Real.pvLogIntegral 2 := by
      linarith [Real.pvLogIntegral_sub_logIntegral_eq (by linarith : 1 < x)]
    have htri : |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| ≤
        |((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x)| + |Real.pvLogIntegral 2| := by
      rw [hid]
      exact abs_add_le _ _
    have hrpow_ge1 : 1 ≤ x ^ ((1 / 2 : ℝ) + ε) := Real.one_le_rpow (by linarith) (by positivity)
    calc |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)|
        ≤ C₁ * x ^ ((1 / 2 : ℝ) + ε) + |Real.pvLogIntegral 2| * 1 := by
          linarith [hbd x hx2]
      _ ≤ C₁ * x ^ ((1 / 2 : ℝ) + ε) + |Real.pvLogIntegral 2| * x ^ ((1 / 2 : ℝ) + ε) := by
          gcongr
      _ = (C₁ + |Real.pvLogIntegral 2|) * x ^ ((1 / 2 : ℝ) + ε) := by ring

/-- Characterization 6: `RiemannHypothesis` holds iff there exists `X₀ > 0` such that
`|π(⌊x⌋₊) - li(x)| < √x log x / (8π)` for all `x > X₀`. -/
theorem riemannHypothesis_iff_exists_abs_primeCounting_sub_pvLogIntegral_lt_sqrt_mul_log_div_eight_pi :
    RiemannHypothesis ↔
      ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ < x →
        |((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x)| <
          Real.sqrt x * Real.log x / (8 * Real.pi) := by
  refine ⟨exists_abs_primeCounting_sub_pvLogIntegral_lt_sqrt_mul_log_div_eight_pi_of_rh, ?_⟩
  intro ⟨X₀, _, hbd⟩
  refine riemannHypothesis_iff_forall_abs_primeCounting_sub_logIntegral_le_rpow.mpr fun ε hε ↦ ?_
  set X₁ : ℝ := max X₀ 2
  set K : ℝ := (⌊X₁⌋₊.primeCounting : ℝ) + TauCeti.Real.logIntegral X₁ + 1
  have hX₁_ge2 : 2 ≤ X₁ := le_max_right _ _
  have hK_pos : 0 < K := by
    have hli_nn := TauCeti.Real.logIntegral_nonneg hX₁_ge2
    positivity
  set C : ℝ := max (1 / (8 * Real.pi * ε) + |Real.pvLogIntegral 2|) K
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun x hx2 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  rcases lt_or_ge X₁ x with hbig | hsmall
  · have hmain := hbd x (lt_of_le_of_lt (le_max_left _ _) hbig)
    have hlog_le : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx_pos.le hε
    have hrpow_ge1 : 1 ≤ x ^ ((1 / 2 : ℝ) + ε) := Real.one_le_rpow (by linarith) (by positivity)
    have hid : (⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x =
        ((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x) + Real.pvLogIntegral 2 := by
      linarith [Real.pvLogIntegral_sub_logIntegral_eq (by linarith : 1 < x)]
    have htri : |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| ≤
        |((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x)| + |Real.pvLogIntegral 2| := by
      rw [hid]; exact abs_add_le _ _
    have h1 : |((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x)| ≤
        (1 / (8 * Real.pi * ε)) * x ^ ((1 / 2 : ℝ) + ε) := by
      calc |((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x)|
          ≤ Real.sqrt x * Real.log x / (8 * Real.pi) := hmain.le
        _ ≤ x ^ (1 / 2 : ℝ) * (x ^ ε / ε) / (8 * Real.pi) := by
            rw [Real.sqrt_eq_rpow]
            gcongr
        _ = (1 / (8 * Real.pi * ε)) * (x ^ (1 / 2 : ℝ) * x ^ ε) := by
            field_simp [Real.pi_pos.ne', hε.ne']
        _ = (1 / (8 * Real.pi * ε)) * x ^ ((1 / 2 : ℝ) + ε) := by rw [← Real.rpow_add hx_pos]
    calc |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)|
        ≤ (1 / (8 * Real.pi * ε)) * x ^ ((1 / 2 : ℝ) + ε) + |Real.pvLogIntegral 2| * 1 := by
          linarith
      _ ≤ (1 / (8 * Real.pi * ε)) * x ^ ((1 / 2 : ℝ) + ε) +
            |Real.pvLogIntegral 2| * x ^ ((1 / 2 : ℝ) + ε) := by gcongr
      _ = (1 / (8 * Real.pi * ε) + |Real.pvLogIntegral 2|) * x ^ ((1 / 2 : ℝ) + ε) := by ring
      _ ≤ C * x ^ ((1 / 2 : ℝ) + ε) := by gcongr; exact le_max_left _ _
  · have hpi_le : (⌊x⌋₊.primeCounting : ℝ) ≤ (⌊X₁⌋₊.primeCounting : ℝ) :=
      Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono hsmall))
    have hli_le : TauCeti.Real.logIntegral x ≤ TauCeti.Real.logIntegral X₁ :=
      logIntegral_mono hx2 hsmall
    have hli_nn : 0 ≤ TauCeti.Real.logIntegral x := TauCeti.Real.logIntegral_nonneg hx2
    have habs : |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| ≤ K := by
      rw [abs_le]
      have hX₁_li_nn : 0 ≤ TauCeti.Real.logIntegral X₁ := TauCeti.Real.logIntegral_nonneg hX₁_ge2
      constructor <;> dsimp only [K] <;> linarith [Nat.cast_nonneg (α := ℝ) ⌊x⌋₊.primeCounting]
    have hrpow_ge1 : 1 ≤ x ^ ((1 / 2 : ℝ) + ε) := Real.one_le_rpow (by linarith) (by positivity)
    calc |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)|
        ≤ K := habs
      _ ≤ C := le_max_right _ _
      _ = C * 1 := (mul_one _).symm
      _ ≤ C * x ^ ((1 / 2 : ℝ) + ε) := mul_le_mul_of_nonneg_left hrpow_ge1 hC_pos.le

end MathPapers.VonKochPrimeError
