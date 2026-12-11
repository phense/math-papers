module

public import RobinLagariasDivisorBounds.ExplicitPsi1Mertens
public import RobinLagariasDivisorBounds.CAStructure
public import RobinLagariasDivisorBounds.Certificates
public import PaperLib.NumberTheory.ColossallyAbundant.TiedPrimeBridge

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.NumberTheory.ArithmeticFunction.RobinOscillation

/-!
# Robin's Inequality and Its Equivalence to the Riemann Hypothesis

This module completes the conditional RH proof of Robin's inequality (`robinQuotient_lt_exp_gamma_of_rh`,
`robin_inequality_of_rh`, `ramanujanT_pos_of_rh`) and the full bidirectional equivalence with
`RiemannHypothesis` (`robinQuotient_iff_riemannHypothesis`, `robin_iff_riemannHypothesis`,
`ramanujanT_iff_riemannHypothesis`), with sharp failure at `n = 5040` (`robin_sharp_at_5040`).

Every declaration in this module depends strictly on Lean's standard axioms
`[propext, Classical.choice, Quot.sound]`, without importing any `Pillars`,
`RobinCriterion`, or `PaperLib.NumberTheory.LSeries.RiemannHypothesis` modules.
-/

open Finset Real
open scoped ArithmeticFunction ArithmeticFunction.sigma

public section

namespace MathPapers.RobinLagariasDivisorBounds

/-! ### 1. Zero-Calculus Regime 3 (`q ≥ 200,000,000`) under `RiemannHypothesis` -/

private lemma rpow_inv_nat_pow_eq {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : 0 < n) :
    (x ^ ((1 : ℝ) / (n : ℝ))) ^ n = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [inv_mul_cancel₀ hn0]

private lemma rpow_inv_nat_ge_of_pow_le {x a : ℝ} {n : ℕ} (hx : 0 ≤ x)
    (hn : 0 < n) (hle : a ^ n ≤ x) :
    a ≤ x ^ ((1 : ℝ) / (n : ℝ)) :=
  le_of_pow_le_pow_left₀ hn.ne' (Real.rpow_nonneg hx _)
    (hle.trans_eq (rpow_inv_nat_pow_eq hx hn).symm)

private lemma rpow_inv_nat_le_of_le_pow {x b : ℝ} {n : ℕ} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hn : 0 < n) (hle : x ≤ b ^ n) :
    x ^ ((1 : ℝ) / (n : ℝ)) ≤ b :=
  le_of_pow_le_pow_left₀ hn.ne' hb ((rpow_inv_nat_pow_eq hx hn).symm ▸ hle)

private lemma sqrt_le_of_sq_ge {x c : ℝ} (hc : 0 ≤ c) (hle : x ≤ c ^ 2) :
    Real.sqrt x ≤ c := by
  rw [← Real.sqrt_sq hc]
  exact Real.sqrt_le_sqrt hle

private lemma exp_nineteen_lt : Real.exp (19 : ℝ) < (200000000 : ℝ) := by
  have he := Real.exp_one_lt_d9
  have hep : 0 < Real.exp 1 := Real.exp_pos 1
  have he19 : Real.exp (19 : ℝ) = Real.exp 1 ^ 19 := by
    simp [← Real.exp_nat_mul]
  rw [he19]
  exact (pow_lt_pow_left₀ he hep.le (by norm_num)).trans (by norm_num)

private lemma regime3_base_bounds {qr : ℝ} (hq_r : (200000000 : ℝ) ≤ qr) :
    (118 : ℝ) ≤ qr ^ ((1 : ℝ) / 4) ∧
      (14142 : ℝ) ≤ Real.sqrt qr ∧
      (584 : ℝ) ≤ qr ^ ((1 : ℝ) / 3) ∧
      (19 : ℝ) ≤ Real.log qr := by
  have hq_pos : 0 < qr := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rpow_inv_nat_ge_of_pow_le hq_pos.le (by norm_num) (by norm_num; linarith)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14142)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  · exact rpow_inv_nat_ge_of_pow_le hq_pos.le (by norm_num) (by norm_num; linarith)
  · rw [← Real.log_exp (19 : ℝ)]
    exact Real.log_le_log (Real.exp_pos 19) (exp_nineteen_lt.le.trans hq_r)

private lemma regime3_qr_splits {qr : ℝ} (hq_pos : 0 < qr) :
    qr ^ ((3 : ℝ) / 2) = qr * Real.sqrt qr ∧
      qr ^ ((3 : ℝ) / 4) = Real.sqrt qr * qr ^ ((1 : ℝ) / 4) ∧
      qr = qr ^ ((3 : ℝ) / 4) * qr ^ ((1 : ℝ) / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num,
      Real.rpow_add hq_pos, Real.rpow_one]
  · rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 4 = (1 : ℝ) / 2 + (1 : ℝ) / 4 by norm_num,
      Real.rpow_add hq_pos]
  · calc qr = qr ^ (1 : ℝ) := (Real.rpow_one qr).symm
      _ = qr ^ ((3 : ℝ) / 4 + (1 : ℝ) / 4) := by norm_num
      _ = qr ^ ((3 : ℝ) / 4) * qr ^ ((1 : ℝ) / 4) := Real.rpow_add hq_pos _ _

private lemma regime3_psi_bounds {qr : ℝ} (hq_r : (200000000 : ℝ) ≤ qr) :
    psi1ErrRH qr ≤ (48 / 1000 : ℝ) * qr ^ ((3 : ℝ) / 2) ∧
      psiErrRH qr ≤ (44 / 100 : ℝ) * qr ^ ((3 : ℝ) / 4) := by
  have hq_pos : 0 < qr := by linarith
  obtain ⟨hq14_ge, hsq_ge, _, _⟩ := regime3_base_bounds hq_r
  obtain ⟨hqr_32, hqr_34, _⟩ := regime3_qr_splits hq_pos
  have hsq_pos : 0 < Real.sqrt qr := Real.sqrt_pos.mpr hq_pos
  have hpsi1 : psi1ErrRH qr ≤ (48 / 1000 : ℝ) * qr ^ ((3 : ℝ) / 2) := by
    unfold psi1ErrRH
    rw [hqr_32]
    have h1 : (184 / 100 : ℝ) * qr ≤ ((184 / 100 : ℝ) / 14142) * (qr * Real.sqrt qr) := by
      have hm : (184 / 100 : ℝ) * qr * 14142 ≤ (184 / 100 : ℝ) * qr * Real.sqrt qr :=
        mul_le_mul_of_nonneg_left hsq_ge (by positivity)
      linarith
    have h2 : (18 : ℝ) ≤ (18 / (200000000 * 14142) : ℝ) * (qr * Real.sqrt qr) := by
      have hm : (200000000 : ℝ) * 14142 ≤ qr * Real.sqrt qr :=
        mul_le_mul hq_r hsq_ge (by norm_num) hq_pos.le
      nlinarith
    linarith
  have hpsi : psiErrRH qr ≤ (44 / 100 : ℝ) * qr ^ ((3 : ℝ) / 4) := by
    unfold psiErrRH
    have hsq_p1 : Real.sqrt (psi1ErrRH qr) ≤ Real.sqrt ((48 / 1000 : ℝ) * qr ^ ((3 : ℝ) / 2)) :=
      Real.sqrt_le_sqrt hpsi1
    have hsq_48 : Real.sqrt ((48 / 1000 : ℝ) * qr ^ ((3 : ℝ) / 2)) ≤
        (2191 / 10000 : ℝ) * qr ^ ((3 : ℝ) / 4) := by
      apply sqrt_le_of_sq_ge (by positivity)
      have hsq_pow : (qr ^ ((3 : ℝ) / 4)) ^ 2 = qr ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
        norm_num
      rw [mul_pow, hsq_pow]
      nlinarith [Real.rpow_pos_of_pos hq_pos ((3 : ℝ) / 2)]
    have hsq_le_34 : Real.sqrt qr ≤ qr ^ ((3 : ℝ) / 4) / 118 := by
      rw [le_div_iff₀ (by norm_num), hqr_34]
      exact mul_le_mul_of_nonneg_left hq14_ge hsq_pos.le
    have h1_le_34 : (1 : ℝ) ≤ qr ^ ((3 : ℝ) / 4) / (14142 * 118) := by
      rw [le_div_iff₀ (by norm_num), hqr_34]
      nlinarith [mul_le_mul hsq_ge hq14_ge (by norm_num) hsq_pos.le]
    linarith
  exact ⟨hpsi1, hpsi⟩

private lemma regime3_concav_ub {qr logN : ℝ} (hq_r : (200000000 : ℝ) ≤ qr)
    (hdiff : |logN - qr| ≤ (495 / 1000 : ℝ) * qr ^ ((3 : ℝ) / 4)) :
    (1 / 2 : ℝ) * (logN - qr) ^ 2 * mertensWeight (min qr logN) ≤
      (131 / 1000 : ℝ) / (Real.sqrt qr * Real.log qr) := by
  have hq_pos : 0 < qr := by linarith
  have hsq_pos : 0 < Real.sqrt qr := Real.sqrt_pos.mpr hq_pos
  obtain ⟨hq14_ge, hsq_ge, _, hlogq_ge⟩ := regime3_base_bounds hq_r
  obtain ⟨hqr_32, hqr_34, hqr_mul_14⟩ := regime3_qr_splits hq_pos
  obtain ⟨hpsi1, _⟩ := regime3_psi_bounds hq_r
  have hlogq_pos : 0 < Real.log qr := by linarith
  have hq34_pos : 0 < qr ^ ((3 : ℝ) / 4) := by positivity
  have hq34_div : qr ^ ((3 : ℝ) / 4) ≤ qr / 118 := by
    rw [le_div_iff₀ (by norm_num)]
    calc qr ^ ((3 : ℝ) / 4) * 118 ≤ qr ^ ((3 : ℝ) / 4) * qr ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hq14_ge hq34_pos.le
      _ = qr := hqr_mul_14.symm
  have hmin_ge : (995 / 1000 : ℝ) * qr ≤ min qr logN := by
    rw [abs_le] at hdiff
    refine le_min (by linarith) (by linarith)
  have hmert_le : mertensWeight (min qr logN) ≤ mertensWeight ((995 / 1000 : ℝ) * qr) :=
    mertensWeight_antitone (by linarith) hmin_ge
  have hlog_995 : Real.log qr - 6 / 1000 ≤ Real.log ((995 / 1000 : ℝ) * qr) := by
    rw [Real.log_mul (by norm_num) hq_pos.ne']
    have hinv : Real.log (995 / 1000 : ℝ) = -Real.log (1000 / 995 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    have hub : Real.log (1000 / 995 : ℝ) ≤ (1000 / 995 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hlog_995_1899 : (1899 / 100 : ℝ) ≤ Real.log ((995 / 1000 : ℝ) * qr) := by linarith
  have hlog_995_prop : (999 / 1000 : ℝ) * Real.log qr ≤ Real.log ((995 / 1000 : ℝ) * qr) := by
    linarith
  have hlog_995_pos : 0 < Real.log ((995 / 1000 : ℝ) * qr) := by linarith
  have hmert_995_ub : mertensWeight ((995 / 1000 : ℝ) * qr) ≤
      ((1 + 100 / 1899) / ((995 / 1000 : ℝ) ^ 2 * (999 / 1000 : ℝ))) / (qr ^ 2 * Real.log qr) := by
    have ht_pos : 0 < (995 / 1000 : ℝ) * qr := by positivity
    have hmert_split : mertensWeight ((995 / 1000 : ℝ) * qr) =
        ((Real.log ((995 / 1000 : ℝ) * qr) + 1) / Real.log ((995 / 1000 : ℝ) * qr)) /
          (((995 / 1000 : ℝ) * qr) ^ 2 * Real.log ((995 / 1000 : ℝ) * qr)) := by
      unfold mertensWeight
      field_simp [ht_pos.ne', hlog_995_pos.ne']
    have hnum : (Real.log ((995 / 1000 : ℝ) * qr) + 1) / Real.log ((995 / 1000 : ℝ) * qr) ≤
        1 + 100 / 1899 := by
      rw [add_div, div_self hlog_995_pos.ne']
      have h1 : 1 / Real.log ((995 / 1000 : ℝ) * qr) ≤ 1 / (1899 / 100 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog_995_1899
      linarith
    have hden : (995 / 1000 : ℝ) ^ 2 * (999 / 1000 : ℝ) * (qr ^ 2 * Real.log qr) ≤
        ((995 / 1000 : ℝ) * qr) ^ 2 * Real.log ((995 / 1000 : ℝ) * qr) := by
      have hsq_eq : ((995 / 1000 : ℝ) * qr) ^ 2 = (995 / 1000 : ℝ) ^ 2 * qr ^ 2 := by ring
      rw [hsq_eq]
      calc (995 / 1000 : ℝ) ^ 2 * (999 / 1000 : ℝ) * (qr ^ 2 * Real.log qr)
          = (995 / 1000 : ℝ) ^ 2 * qr ^ 2 * ((999 / 1000 : ℝ) * Real.log qr) := by ring
        _ ≤ (995 / 1000 : ℝ) ^ 2 * qr ^ 2 * Real.log ((995 / 1000 : ℝ) * qr) :=
          mul_le_mul_of_nonneg_left hlog_995_prop (by positivity)
    rw [hmert_split]
    conv_rhs => rw [div_div]
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  have hconcav_term_le :
      (1 / 2 : ℝ) * (logN - qr) ^ 2 * mertensWeight (min qr logN) ≤
        (131 / 1000 : ℝ) / (Real.sqrt qr * Real.log qr) := by
    have hsq_diff : (logN - qr) ^ 2 ≤ ((495 / 1000 : ℝ) * qr ^ ((3 : ℝ) / 4)) ^ 2 := by
      rw [← sq_abs (logN - qr)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    have h34_sq : (qr ^ ((3 : ℝ) / 4)) ^ 2 = qr ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; norm_num
    rw [mul_pow, h34_sq, hqr_32] at hsq_diff
    have hmert_nn : 0 ≤ mertensWeight (min qr logN) :=
      (mertensWeight_pos (by linarith)).le
    have hprod1 : (1 / 2 : ℝ) * (logN - qr) ^ 2 * mertensWeight (min qr logN) ≤
        (1 / 2 : ℝ) * ((495 / 1000 : ℝ) ^ 2 * (qr * Real.sqrt qr)) *
          (((1 + 100 / 1899) / ((995 / 1000 : ℝ) ^ 2 * (999 / 1000 : ℝ))) / (qr ^ 2 * Real.log qr)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsq_diff (by norm_num)) (hmert_le.trans hmert_995_ub)
        hmert_nn (by positivity)
    have hsimp : (1 / 2 : ℝ) * ((495 / 1000 : ℝ) ^ 2 * (qr * Real.sqrt qr)) *
          (((1 + 100 / 1899) / ((995 / 1000 : ℝ) ^ 2 * (999 / 1000 : ℝ))) / (qr ^ 2 * Real.log qr)) =
        ((1 / 2 : ℝ) * (495 / 1000 : ℝ) ^ 2 * (1 + 100 / 1899) /
          ((995 / 1000 : ℝ) ^ 2 * (999 / 1000 : ℝ))) / (Real.sqrt qr * Real.log qr) := by
      have hsq_sq : Real.sqrt qr * Real.sqrt qr = qr := Real.mul_self_sqrt hq_pos.le
      field_simp [hq_pos.ne', hlogq_pos.ne', hsq_pos.ne']
      nlinarith [hsq_sq]
    rw [hsimp] at hprod1
    exact hprod1.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  exact hconcav_term_le

private lemma regime3_tail_ub {qr : ℝ} (hq_r : (200000000 : ℝ) ≤ qr) :
    mertensPsiTailUB qr ≤ (255 / 1000 : ℝ) / (Real.sqrt qr * Real.log qr) := by
  have hq_pos : 0 < qr := by linarith
  have hsq_pos : 0 < Real.sqrt qr := Real.sqrt_pos.mpr hq_pos
  obtain ⟨_, hsq_ge, _, hlogq_ge⟩ := regime3_base_bounds hq_r
  obtain ⟨hqr_32, _, _⟩ := regime3_qr_splits hq_pos
  obtain ⟨hpsi1, _⟩ := regime3_psi_bounds hq_r
  have hlogq_pos : 0 < Real.log qr := by linarith
  unfold mertensPsiTailUB
  have hmert_q : mertensWeight qr ≤ (20 / 19 : ℝ) / (qr ^ 2 * Real.log qr) := by
    have hmert_split : mertensWeight qr =
        ((Real.log qr + 1) / Real.log qr) / (qr ^ 2 * Real.log qr) := by
      unfold mertensWeight
      field_simp [hq_pos.ne', hlogq_pos.ne']
    have hnum : (Real.log qr + 1) / Real.log qr ≤ (20 / 19 : ℝ) := by
      rw [add_div, div_self hlogq_pos.ne']
      have h1 : 1 / Real.log qr ≤ 1 / (19 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogq_ge
      linarith
    rw [hmert_split]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hterm1 : psi1ErrRH qr * mertensWeight qr ≤ (51 / 1000 : ℝ) / (Real.sqrt qr * Real.log qr) := by
    have h1 : psi1ErrRH qr * mertensWeight qr ≤
        ((48 / 1000 : ℝ) * (qr * Real.sqrt qr)) * ((20 / 19 : ℝ) / (qr ^ 2 * Real.log qr)) := by
      rw [← hqr_32]
      exact mul_le_mul hpsi1 hmert_q (mertensWeight_pos (by linarith)).le (by positivity)
    have hsimp : ((48 / 1000 : ℝ) * (qr * Real.sqrt qr)) * ((20 / 19 : ℝ) / (qr ^ 2 * Real.log qr)) =
        ((48 / 1000 : ℝ) * (20 / 19 : ℝ)) / (Real.sqrt qr * Real.log qr) := by
      have hsq_sq : Real.sqrt qr * Real.sqrt qr = qr := Real.mul_self_sqrt hq_pos.le
      field_simp [hq_pos.ne', hlogq_pos.ne', hsq_pos.ne']
      nlinarith [hsq_sq]
    rw [hsimp] at h1
    exact h1.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hK_le : (2 + 3 / Real.log qr + 2 / (Real.log qr) ^ 2) / Real.log qr ≤
      (2 + 3 / 19 + 2 / 361 : ℝ) / Real.log qr := by
    refine div_le_div_of_nonneg_right ?_ hlogq_pos.le
    have h1 : 3 / Real.log qr ≤ 3 / (19 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogq_ge
    have h2 : 2 / (Real.log qr) ^ 2 ≤ 2 / (361 : ℝ) := by
      refine div_le_div_of_nonneg_left (by norm_num) (by norm_num) ?_
      have hsq19 : (19 : ℝ) ^ 2 ≤ (Real.log qr) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hlogq_ge 2
      linarith
    linarith
  have hS_le : (94 / 1000 : ℝ) / Real.sqrt qr + (184 / 100 : ℝ) / qr + 9 / qr ^ 2 ≤
      (9414 / 100000 : ℝ) / Real.sqrt qr := by
    have h1 : (184 / 100 : ℝ) / qr ≤ (184 / 100 / 14142 : ℝ) / Real.sqrt qr := by
      rw [div_le_div_iff₀ hq_pos hsq_pos]
      have hsq_sq : Real.sqrt qr * Real.sqrt qr = qr := Real.mul_self_sqrt hq_pos.le
      nlinarith [mul_le_mul_of_nonneg_left hsq_ge hsq_pos.le]
    have h2 : 9 / qr ^ 2 ≤ (9 / (200000000 * 14142) : ℝ) / Real.sqrt qr := by
      rw [div_le_div_iff₀ (pow_pos hq_pos 2) hsq_pos]
      have hsq_sq : Real.sqrt qr * Real.sqrt qr = qr := Real.mul_self_sqrt hq_pos.le
      have hqr3 : (200000000 * 14142 : ℝ) * Real.sqrt qr ≤ qr ^ 2 := by
        have hm : (200000000 : ℝ) * 14142 ≤ qr * Real.sqrt qr :=
          mul_le_mul hq_r hsq_ge (by norm_num) hq_pos.le
        have hsq2 : qr * Real.sqrt qr * Real.sqrt qr = qr ^ 2 := by nlinarith [hsq_sq]
        nlinarith [hsq_pos]
      linarith
    have hsum_coef : (94 / 1000 : ℝ) + 184 / 100 / 14142 + 9 / (200000000 * 14142) ≤ 9414 / 100000 := by
      norm_num
    have hcomb : (94 / 1000 : ℝ) / Real.sqrt qr + (184 / 100 / 14142 : ℝ) / Real.sqrt qr +
          (9 / (200000000 * 14142) : ℝ) / Real.sqrt qr =
        ((94 / 1000 : ℝ) + 184 / 100 / 14142 + 9 / (200000000 * 14142)) / Real.sqrt qr := by
      ring
    have hdiv := div_le_div_of_nonneg_right hsum_coef hsq_pos.le
    linarith
  have hterm2 :
      ((2 + 3 / Real.log qr + 2 / (Real.log qr) ^ 2) / Real.log qr) *
          ((94 / 1000 : ℝ) / Real.sqrt qr + (184 / 100 : ℝ) / qr + 9 / qr ^ 2) ≤
        (204 / 1000 : ℝ) / (Real.sqrt qr * Real.log qr) := by
    have hprod := mul_le_mul hK_le hS_le (by positivity) (by positivity)
    have hsimp : ((2 + 3 / 19 + 2 / 361 : ℝ) / Real.log qr) * ((9414 / 100000 : ℝ) / Real.sqrt qr) =
        ((2 + 3 / 19 + 2 / 361 : ℝ) * (9414 / 100000 : ℝ)) / (Real.sqrt qr * Real.log qr) := by
      ring
    rw [hsimp] at hprod
    exact hprod.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  calc psi1ErrRH qr * mertensWeight qr +
        ((2 + 3 / Real.log qr + 2 / (Real.log qr) ^ 2) / Real.log qr) *
          ((94 / 1000 : ℝ) / Real.sqrt qr + (184 / 100 : ℝ) / qr + 9 / qr ^ 2)
      ≤ (51 / 1000 : ℝ) / (Real.sqrt qr * Real.log qr) +
          (204 / 1000 : ℝ) / (Real.sqrt qr * Real.log qr) := add_le_add hterm1 hterm2
    _ = (255 / 1000 : ℝ) / (Real.sqrt qr * Real.log qr) := by ring

private lemma regime3_lhs_le {qr logN : ℝ} (hq_r : (200000000 : ℝ) ≤ qr)
    (hdiff : |logN - qr| ≤ (495 / 1000 : ℝ) * qr ^ ((3 : ℝ) / 4)) :
    (1 / 2 : ℝ) * (logN - qr) ^ 2 * mertensWeight (min qr logN) + mertensPsiTailUB qr ≤
      (39 / 100 : ℝ) / (Real.sqrt qr * Real.log qr) := by
  have hconcav := regime3_concav_ub hq_r hdiff
  have htail := regime3_tail_ub hq_r
  have hq_pos : 0 < qr := by linarith
  have hsq_pos : 0 < Real.sqrt qr := Real.sqrt_pos.mpr hq_pos
  obtain ⟨_, _, _, hlogq_ge⟩ := regime3_base_bounds hq_r
  have hlogq_pos : 0 < Real.log qr := by linarith
  calc (1 / 2 : ℝ) * (logN - qr) ^ 2 * mertensWeight (min qr logN) + mertensPsiTailUB qr
      ≤ (131 / 1000 : ℝ) / (Real.sqrt qr * Real.log qr) +
          (255 / 1000 : ℝ) / (Real.sqrt qr * Real.log qr) := add_le_add hconcav htail
    _ = (386 / 1000 : ℝ) / (Real.sqrt qr * Real.log qr) := by ring
    _ ≤ (39 / 100 : ℝ) / (Real.sqrt qr * Real.log qr) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)

private lemma regime3_abel_const_bounds :
    2 * Real.sqrt (47 / 1000 : ℝ) ≤ 434 / 1000 ∧
      2 * Real.sqrt (184 / 100 : ℝ) + (94 / 1000 : ℝ) ≤ 281 / 100 ∧
      2 * Real.sqrt 18 + (184 / 100 : ℝ) ≤ 1033 / 100 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Real.sqrt (47 / 1000 : ℝ) ≤ 217 / 1000 :=
      sqrt_le_of_sq_ge (by norm_num) (by norm_num)
    linarith
  · have h1 : Real.sqrt (184 / 100 : ℝ) ≤ 1358 / 1000 :=
      sqrt_le_of_sq_ge (by norm_num) (by norm_num)
    linarith
  · have h1 : Real.sqrt 18 ≤ 4243 / 1000 :=
      sqrt_le_of_sq_ge (by norm_num) (by norm_num)
    linarith

private lemma regime3_Y2_bounds {qr Y2 : ℝ} (hq_r : (200000000 : ℝ) ≤ qr)
    (hY2_def : Y2 = (143 / 100 : ℝ) * Real.sqrt qr) :
    (20000 : ℝ) ≤ Y2 ∧ (95 / 10 : ℝ) ≤ Real.log Y2 ∧
      Real.log Y2 ≤ (523 / 1000 : ℝ) * Real.log qr ∧
      1 / Real.log Y2 ≤ 2 / Real.log qr ∧
      (11 : ℝ) ≤ Y2 ^ ((1 : ℝ) / 4) ∧ (141 : ℝ) ≤ Real.sqrt Y2 := by
  have hq_pos : 0 < qr := by linarith
  have hsq_pos : 0 < Real.sqrt qr := Real.sqrt_pos.mpr hq_pos
  obtain ⟨_, hsq_ge, _, hlogq_ge⟩ := regime3_base_bounds hq_r
  have hlogq_pos : 0 < Real.log qr := by linarith
  have hY2_ge : (20000 : ℝ) ≤ Y2 := by rw [hY2_def]; linarith
  have hY2_pos : 0 < Y2 := by linarith
  have hlogY2_eq : Real.log Y2 = Real.log (143 / 100 : ℝ) + (1 / 2 : ℝ) * Real.log qr := by
    rw [hY2_def, Real.log_mul (by norm_num) hsq_pos.ne', Real.sqrt_eq_rpow, Real.log_rpow hq_pos]
  have hlog_143_nn : 0 < Real.log (143 / 100 : ℝ) := Real.log_pos (by norm_num)
  have hlog_143_ub : Real.log (143 / 100 : ℝ) ≤ 43 / 100 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 143 / 100)]
  have hlogY2_lb_num : (95 / 10 : ℝ) ≤ Real.log Y2 := by linarith
  have hlogY2_ub : Real.log Y2 ≤ (523 / 1000 : ℝ) * Real.log qr := by linarith
  have hlogY2_pos : 0 < Real.log Y2 := by linarith
  have hinv_logY2 : 1 / Real.log Y2 ≤ 2 / Real.log qr := by
    rw [div_le_div_iff₀ hlogY2_pos hlogq_pos]; linarith
  have hY2_14_ge : (11 : ℝ) ≤ Y2 ^ ((1 : ℝ) / 4) :=
    rpow_inv_nat_ge_of_pow_le hY2_pos.le (by norm_num) (by norm_num; linarith)
  have hY2_sq_ge : (141 : ℝ) ≤ Real.sqrt Y2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  exact ⟨hY2_ge, hlogY2_lb_num, hlogY2_ub, hinv_logY2, hY2_14_ge, hY2_sq_ge⟩

private lemma regime3_Y2_neg_rpow {Y2 : ℝ} (hY2_ge : (20000 : ℝ) ≤ Y2)
    (h14 : (11 : ℝ) ≤ Y2 ^ ((1 : ℝ) / 4)) (hsq : (141 : ℝ) ≤ Real.sqrt Y2) :
    Y2 ^ (-(5 / 4 : ℝ)) ≤ (1 / 11 : ℝ) / Y2 ∧
      Y2 ^ (-(3 / 2 : ℝ)) ≤ (1 / 141 : ℝ) / Y2 ∧
      Y2 ^ (-(2 : ℝ)) ≤ (1 / 20000 : ℝ) / Y2 := by
  have hY2_pos : 0 < Y2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.rpow_neg hY2_pos.le, show (5 : ℝ) / 4 = 1 + (1 : ℝ) / 4 by norm_num,
      Real.rpow_add hY2_pos, Real.rpow_one, show (1 / 11 : ℝ) / Y2 = (Y2 * 11)⁻¹ by ring]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left h14 hY2_pos.le)
  · rw [Real.rpow_neg hY2_pos.le, show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num,
      Real.rpow_add hY2_pos, Real.rpow_one, ← Real.sqrt_eq_rpow,
      show (1 / 141 : ℝ) / Y2 = (Y2 * 141)⁻¹ by ring]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hsq hY2_pos.le)
  · rw [Real.rpow_neg hY2_pos.le, Real.rpow_two, show (1 / 20000 : ℝ) / Y2 = (Y2 * 20000)⁻¹ by ring]
    exact inv_anti₀ (by positivity) (by nlinarith : Y2 * 20000 ≤ Y2 ^ 2)

private lemma regime3_qr_neg_rpow {qr : ℝ} (hq_r : (200000000 : ℝ) ≤ qr) :
    qr ^ (-(5 / 4 : ℝ)) ≤ (1 / (14142 * 118) : ℝ) / Real.sqrt qr ∧
      qr ^ (-(3 / 2 : ℝ)) ≤ (1 / 200000000 : ℝ) / Real.sqrt qr ∧
      qr ^ (-(2 : ℝ)) ≤ (1 / (200000000 * 14142) : ℝ) / Real.sqrt qr := by
  have hq_pos : 0 < qr := by linarith
  have hsq_pos : 0 < Real.sqrt qr := Real.sqrt_pos.mpr hq_pos
  obtain ⟨hq14_ge, hsq_ge, _, _⟩ := regime3_base_bounds hq_r
  obtain ⟨_, hqr_34, _⟩ := regime3_qr_splits hq_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.rpow_neg hq_pos.le, show (5 : ℝ) / 4 = (1 : ℝ) / 2 + (3 : ℝ) / 4 by norm_num,
      Real.rpow_add hq_pos, ← Real.sqrt_eq_rpow,
      show (1 / (14142 * 118) : ℝ) / Real.sqrt qr = (Real.sqrt qr * (14142 * 118))⁻¹ by ring]
    refine inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ hsq_pos.le)
    rw [hqr_34]
    exact mul_le_mul hsq_ge hq14_ge (by norm_num) hsq_pos.le
  · rw [Real.rpow_neg hq_pos.le, show (3 : ℝ) / 2 = (1 : ℝ) / 2 + 1 by norm_num,
      Real.rpow_add hq_pos, Real.rpow_one, ← Real.sqrt_eq_rpow,
      show (1 / 200000000 : ℝ) / Real.sqrt qr = (Real.sqrt qr * 200000000)⁻¹ by ring]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hq_r hsq_pos.le)
  · rw [Real.rpow_neg hq_pos.le, Real.rpow_two,
      show (1 / (200000000 * 14142) : ℝ) / Real.sqrt qr = (Real.sqrt qr * (200000000 * 14142))⁻¹ by ring]
    refine inv_anti₀ (by positivity) ?_
    have h1 : (200000000 * 14142 : ℝ) ≤ qr * Real.sqrt qr :=
      mul_le_mul hq_r hsq_ge (by norm_num) hq_pos.le
    have hsq2 : qr * Real.sqrt qr * Real.sqrt qr = qr ^ 2 := by nlinarith [Real.mul_self_sqrt hq_pos.le]
    nlinarith [hsq_pos]

private lemma regime3_abel_main {qr Y2 : ℝ} (hq_r : (200000000 : ℝ) ≤ qr)
    (hY2_def : Y2 = (143 / 100 : ℝ) * Real.sqrt qr) :
    (1 - 1 / (95 / 10 : ℝ)) * (1 / ((143 / 100 : ℝ) * (523 / 1000 : ℝ))) /
        (Real.sqrt qr * Real.log qr) - (1 / 14142 : ℝ) / (Real.sqrt qr * Real.log qr) ≤
      (1 / (Y2 * Real.log Y2) - 1 / (Y2 * (Real.log Y2) ^ 2)) -
        (1 / (qr * Real.log qr) - 1 / (qr * (Real.log qr) ^ 2)) := by
  have hq_pos : 0 < qr := by linarith
  have hsq_pos : 0 < Real.sqrt qr := Real.sqrt_pos.mpr hq_pos
  obtain ⟨_, hsq_ge, _, hlogq_ge⟩ := regime3_base_bounds hq_r
  have hlogq_pos : 0 < Real.log qr := by linarith
  obtain ⟨hY2_ge, hlogY2_lb_num, hlogY2_ub, _, _, _⟩ := regime3_Y2_bounds hq_r hY2_def
  have hY2_pos : 0 < Y2 := by linarith
  have hlogY2_pos : 0 < Real.log Y2 := by linarith
  have hmain_y2 : (1 - 1 / (95 / 10 : ℝ)) * (1 / ((143 / 100 : ℝ) * (523 / 1000 : ℝ))) /
        (Real.sqrt qr * Real.log qr) ≤
      1 / (Y2 * Real.log Y2) - 1 / (Y2 * (Real.log Y2) ^ 2) := by
    have hfac : 1 / (Y2 * Real.log Y2) - 1 / (Y2 * (Real.log Y2) ^ 2) =
        (1 - 1 / Real.log Y2) / (Y2 * Real.log Y2) := by
      field_simp [hY2_pos.ne', hlogY2_pos.ne']
    rw [hfac]
    have h1_log : 1 - 1 / (95 / 10 : ℝ) ≤ 1 - 1 / Real.log Y2 := by
      have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) hlogY2_lb_num
      linarith
    have hden_le : Y2 * Real.log Y2 ≤ (143 / 100 : ℝ) * (523 / 1000 : ℝ) * (Real.sqrt qr * Real.log qr) := by
      calc Y2 * Real.log Y2
          ≤ Y2 * ((523 / 1000 : ℝ) * Real.log qr) :=
            mul_le_mul_of_nonneg_left hlogY2_ub (by linarith)
        _ = (143 / 100 : ℝ) * (523 / 1000 : ℝ) * (Real.sqrt qr * Real.log qr) := by
            rw [hY2_def]; ring
    have h1_log_nn : 0 ≤ 1 - 1 / Real.log Y2 := by
      have h1_le : 1 ≤ Real.log Y2 := by linarith
      rw [sub_nonneg, div_le_one hlogY2_pos]
      exact h1_le
    calc (1 - 1 / (95 / 10 : ℝ)) * (1 / ((143 / 100 : ℝ) * (523 / 1000 : ℝ))) /
            (Real.sqrt qr * Real.log qr)
        = (1 - 1 / (95 / 10 : ℝ)) /
            ((143 / 100 : ℝ) * (523 / 1000 : ℝ) * (Real.sqrt qr * Real.log qr)) := by ring
      _ ≤ (1 - 1 / Real.log Y2) /
            ((143 / 100 : ℝ) * (523 / 1000 : ℝ) * (Real.sqrt qr * Real.log qr)) :=
        div_le_div_of_nonneg_right h1_log (by positivity)
      _ ≤ (1 - 1 / Real.log Y2) / (Y2 * Real.log Y2) :=
        div_le_div_of_nonneg_left h1_log_nn (mul_pos hY2_pos hlogY2_pos) hden_le
  have hmain_q : 1 / (qr * Real.log qr) - 1 / (qr * (Real.log qr) ^ 2) ≤
      (1 / 14142 : ℝ) / (Real.sqrt qr * Real.log qr) := by
    have hsub : 1 / (qr * Real.log qr) - 1 / (qr * (Real.log qr) ^ 2) ≤ 1 / (qr * Real.log qr) := by
      have : 0 ≤ 1 / (qr * (Real.log qr) ^ 2) := by positivity
      linarith
    refine hsub.trans ?_
    rw [div_le_div_iff₀ (mul_pos hq_pos hlogq_pos) (mul_pos hsq_pos hlogq_pos)]
    have hsq_sq : Real.sqrt qr * Real.sqrt qr = qr := Real.mul_self_sqrt hq_pos.le
    nlinarith [mul_le_mul_of_nonneg_left hsq_ge (mul_pos hsq_pos hlogq_pos).le]
  linarith

private lemma regime3_abel_interr_bd {qr Y2 : ℝ} (hq_r : (200000000 : ℝ) ≤ qr)
    (hY2_def : Y2 = (143 / 100 : ℝ) * Real.sqrt qr) :
    ((2 + 1 / Real.log Y2) / Real.log Y2) *
        (2 * Real.sqrt (47 / 1000 : ℝ) * (4 / 5 : ℝ) * Y2 ^ (-(5 / 4 : ℝ)) +
          (2 * Real.sqrt (184 / 100 : ℝ) + (94 / 1000 : ℝ) + (739 / 100 : ℝ)) * (2 / 3 : ℝ) *
            Y2 ^ (-(3 / 2 : ℝ)) +
          (2 * Real.sqrt 18 + (184 / 100 : ℝ)) * (1 / 2 : ℝ) * Y2 ^ (-(2 : ℝ))) ≤
      (236 / 1000 : ℝ) / (Real.sqrt qr * Real.log qr) := by
  have hq_pos : 0 < qr := by linarith
  have hsq_pos : 0 < Real.sqrt qr := Real.sqrt_pos.mpr hq_pos
  obtain ⟨_, _, _, hlogq_ge⟩ := regime3_base_bounds hq_r
  have hlogq_pos : 0 < Real.log qr := by linarith
  obtain ⟨hc34_ub, hc12y_ub, hc0_ub⟩ := regime3_abel_const_bounds
  obtain ⟨hY2_ge, hlogY2_lb_num, _, hinv_logY2, hY2_14, hY2_sq⟩ := regime3_Y2_bounds hq_r hY2_def
  obtain ⟨hY2_m54, hY2_m32, hY2_m2⟩ := regime3_Y2_neg_rpow hY2_ge hY2_14 hY2_sq
  have hY2_pos : 0 < Y2 := by linarith
  have hlogY2_pos : 0 < Real.log Y2 := by linarith
  have hsum_y2 :
      2 * Real.sqrt (47 / 1000 : ℝ) * (4 / 5 : ℝ) * Y2 ^ (-(5 / 4 : ℝ)) +
        (2 * Real.sqrt (184 / 100 : ℝ) + (94 / 1000 : ℝ) + (739 / 100 : ℝ)) * (2 / 3 : ℝ) *
          Y2 ^ (-(3 / 2 : ℝ)) +
        (2 * Real.sqrt 18 + (184 / 100 : ℝ)) * (1 / 2 : ℝ) * Y2 ^ (-(2 : ℝ)) ≤
      ((434 / 1000 : ℝ) * (4 / 5) * (1 / 11) + (281 / 100 + 739 / 100) * (2 / 3) * (1 / 141) +
        (1033 / 100) * (1 / 2) * (1 / 20000)) / ((143 / 100 : ℝ) * Real.sqrt qr) := by
    have ha := mul_le_mul (by linarith : 2 * Real.sqrt (47 / 1000 : ℝ) * (4 / 5 : ℝ) ≤ (434 / 1000 : ℝ) * (4 / 5))
      hY2_m54 (Real.rpow_nonneg hY2_pos.le _) (by positivity)
    have hb := mul_le_mul
      (by linarith : (2 * Real.sqrt (184 / 100 : ℝ) + (94 / 1000 : ℝ) + (739 / 100 : ℝ)) * (2 / 3 : ℝ) ≤
        ((281 / 100 : ℝ) + 739 / 100) * (2 / 3))
      hY2_m32 (Real.rpow_nonneg hY2_pos.le _) (by positivity)
    have hc := mul_le_mul (by linarith : (2 * Real.sqrt 18 + (184 / 100 : ℝ)) * (1 / 2 : ℝ) ≤ (1033 / 100 : ℝ) * (1 / 2))
      hY2_m2 (Real.rpow_nonneg hY2_pos.le _) (by positivity)
    have hcomb :
        (434 / 1000 : ℝ) * (4 / 5 : ℝ) * ((1 / 11 : ℝ) / Y2) +
          ((281 / 100 : ℝ) + 739 / 100) * (2 / 3 : ℝ) * ((1 / 141 : ℝ) / Y2) +
          (1033 / 100 : ℝ) * (1 / 2 : ℝ) * ((1 / 20000 : ℝ) / Y2) =
        ((434 / 1000 : ℝ) * (4 / 5) * (1 / 11) + (281 / 100 + 739 / 100) * (2 / 3) * (1 / 141) +
          (1033 / 100) * (1 / 2) * (1 / 20000)) / ((143 / 100 : ℝ) * Real.sqrt qr) := by
      rw [hY2_def]; ring
    linarith
  have hfac1 : (2 + 1 / Real.log Y2) / Real.log Y2 ≤ ((2 + 1 / (95 / 10 : ℝ)) * 2) / Real.log qr := by
    have hnum : 2 + 1 / Real.log Y2 ≤ 2 + 1 / (95 / 10 : ℝ) := by
      have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) hlogY2_lb_num
      linarith
    calc (2 + 1 / Real.log Y2) / Real.log Y2
        = (2 + 1 / Real.log Y2) * (1 / Real.log Y2) := div_eq_mul_one_div _ _
      _ ≤ (2 + 1 / (95 / 10 : ℝ)) * (2 / Real.log qr) :=
        mul_le_mul hnum hinv_logY2 (by positivity) (by norm_num)
      _ = ((2 + 1 / (95 / 10 : ℝ)) * 2) / Real.log qr := by ring
  have hprod := mul_le_mul hfac1 hsum_y2 (by positivity) (by positivity)
  have hsimp : (((2 + 1 / (95 / 10 : ℝ)) * 2) / Real.log qr) *
        (((434 / 1000 : ℝ) * (4 / 5) * (1 / 11) + (281 / 100 + 739 / 100) * (2 / 3) * (1 / 141) +
          (1033 / 100) * (1 / 2) * (1 / 20000)) / ((143 / 100 : ℝ) * Real.sqrt qr)) =
      ((((2 + 1 / (95 / 10 : ℝ)) * 2) *
        ((434 / 1000 : ℝ) * (4 / 5) * (1 / 11) + (281 / 100 + 739 / 100) * (2 / 3) * (1 / 141) +
          (1033 / 100) * (1 / 2) * (1 / 20000))) / (143 / 100 : ℝ)) / (Real.sqrt qr * Real.log qr) := by
    ring
  rw [hsimp] at hprod
  exact hprod.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

private lemma regime3_abel_bd_q_and_y {qr Y2 : ℝ} (hq_r : (200000000 : ℝ) ≤ qr)
    (hY2_def : Y2 = (143 / 100 : ℝ) * Real.sqrt qr) :
    (2 * Real.sqrt (47 / 1000 : ℝ) * qr ^ (-(5 / 4 : ℝ)) +
        (2 * Real.sqrt (184 / 100 : ℝ) + (94 / 1000 : ℝ) + (739 / 100 : ℝ)) * qr ^ (-(3 / 2 : ℝ)) +
        (2 * Real.sqrt 18 + (184 / 100 : ℝ)) * qr ^ (-(2 : ℝ))) / Real.log qr ≤
      (1 / 1000 : ℝ) / (Real.sqrt qr * Real.log qr) ∧
    (2 * Real.sqrt (47 / 1000 : ℝ) * Y2 ^ (-(5 / 4 : ℝ)) +
        (2 * Real.sqrt (184 / 100 : ℝ) + (94 / 1000 : ℝ)) * Y2 ^ (-(3 / 2 : ℝ)) +
        (2 * Real.sqrt 18 + (184 / 100 : ℝ)) * Y2 ^ (-(2 : ℝ))) / Real.log Y2 ≤
      (85 / 1000 : ℝ) / (Real.sqrt qr * Real.log qr) := by
  have hq_pos : 0 < qr := by linarith
  have hsq_pos : 0 < Real.sqrt qr := Real.sqrt_pos.mpr hq_pos
  obtain ⟨_, _, _, hlogq_ge⟩ := regime3_base_bounds hq_r
  have hlogq_pos : 0 < Real.log qr := by linarith
  obtain ⟨hc34_ub, hc12y_ub, hc0_ub⟩ := regime3_abel_const_bounds
  obtain ⟨hY2_ge, hlogY2_lb_num, _, hinv_logY2, hY2_14, hY2_sq⟩ := regime3_Y2_bounds hq_r hY2_def
  obtain ⟨hY2_m54, hY2_m32, hY2_m2⟩ := regime3_Y2_neg_rpow hY2_ge hY2_14 hY2_sq
  obtain ⟨hqr_m54, hqr_m32, hqr_m2⟩ := regime3_qr_neg_rpow hq_r
  have hY2_pos : 0 < Y2 := by linarith
  have hlogY2_pos : 0 < Real.log Y2 := by linarith
  refine ⟨?_, ?_⟩
  · have ha := mul_le_mul hc34_ub hqr_m54 (Real.rpow_nonneg hq_pos.le _) (by positivity)
    have hb := mul_le_mul (by linarith : 2 * Real.sqrt (184 / 100 : ℝ) + (94 / 1000 : ℝ) + (739 / 100 : ℝ) ≤
      (281 / 100 : ℝ) + 739 / 100) hqr_m32 (Real.rpow_nonneg hq_pos.le _) (by positivity)
    have hc := mul_le_mul hc0_ub hqr_m2 (Real.rpow_nonneg hq_pos.le _) (by positivity)
    have hsum_coef : (434 / 1000 : ℝ) * (1 / (14142 * 118)) +
        ((281 / 100 : ℝ) + 739 / 100) * (1 / 200000000) +
        (1033 / 100 : ℝ) * (1 / (200000000 * 14142)) ≤ 1 / 1000 := by norm_num
    have hcomb :
        (434 / 1000 : ℝ) * ((1 / (14142 * 118) : ℝ) / Real.sqrt qr) +
          ((281 / 100 : ℝ) + 739 / 100) * ((1 / 200000000 : ℝ) / Real.sqrt qr) +
          (1033 / 100 : ℝ) * ((1 / (200000000 * 14142) : ℝ) / Real.sqrt qr) =
        ((434 / 1000 : ℝ) * (1 / (14142 * 118)) +
          ((281 / 100 : ℝ) + 739 / 100) * (1 / 200000000) +
          (1033 / 100 : ℝ) * (1 / (200000000 * 14142))) / Real.sqrt qr := by ring
    have hdiv := div_le_div_of_nonneg_right hsum_coef hsq_pos.le
    have hnum_le :
        2 * Real.sqrt (47 / 1000 : ℝ) * qr ^ (-(5 / 4 : ℝ)) +
          (2 * Real.sqrt (184 / 100 : ℝ) + (94 / 1000 : ℝ) + (739 / 100 : ℝ)) * qr ^ (-(3 / 2 : ℝ)) +
          (2 * Real.sqrt 18 + (184 / 100 : ℝ)) * qr ^ (-(2 : ℝ)) ≤ (1 / 1000 : ℝ) / Real.sqrt qr := by
      linarith
    calc _ ≤ ((1 / 1000 : ℝ) / Real.sqrt qr) / Real.log qr :=
          div_le_div_of_nonneg_right hnum_le hlogq_pos.le
      _ = (1 / 1000 : ℝ) / (Real.sqrt qr * Real.log qr) := by ring
  · have ha := mul_le_mul hc34_ub hY2_m54 (Real.rpow_nonneg hY2_pos.le _) (by positivity)
    have hb := mul_le_mul hc12y_ub hY2_m32 (Real.rpow_nonneg hY2_pos.le _) (by positivity)
    have hc := mul_le_mul hc0_ub hY2_m2 (Real.rpow_nonneg hY2_pos.le _) (by positivity)
    have hcomb :
        (434 / 1000 : ℝ) * ((1 / 11 : ℝ) / Y2) +
          (281 / 100 : ℝ) * ((1 / 141 : ℝ) / Y2) +
          (1033 / 100 : ℝ) * ((1 / 20000 : ℝ) / Y2) =
        ((434 / 1000 : ℝ) * (1 / 11) + (281 / 100) * (1 / 141) + (1033 / 100) * (1 / 20000)) /
          ((143 / 100 : ℝ) * Real.sqrt qr) := by
      rw [hY2_def]; ring
    have hnum_le :
        2 * Real.sqrt (47 / 1000 : ℝ) * Y2 ^ (-(5 / 4 : ℝ)) +
          (2 * Real.sqrt (184 / 100 : ℝ) + (94 / 1000 : ℝ)) * Y2 ^ (-(3 / 2 : ℝ)) +
          (2 * Real.sqrt 18 + (184 / 100 : ℝ)) * Y2 ^ (-(2 : ℝ)) ≤
        ((434 / 1000 : ℝ) * (1 / 11) + (281 / 100) * (1 / 141) + (1033 / 100) * (1 / 20000)) /
          ((143 / 100 : ℝ) * Real.sqrt qr) := by
      linarith
    rw [div_eq_mul_one_div _ (Real.log Y2)]
    have hprod := mul_le_mul hnum_le hinv_logY2 (by positivity) (by positivity)
    have hsimp : (((434 / 1000 : ℝ) * (1 / 11) + (281 / 100) * (1 / 141) + (1033 / 100) * (1 / 20000)) /
          ((143 / 100 : ℝ) * Real.sqrt qr)) * (2 / Real.log qr) =
        (2 * ((434 / 1000 : ℝ) * (1 / 11) + (281 / 100) * (1 / 141) + (1033 / 100) * (1 / 20000)) /
          (143 / 100 : ℝ)) / (Real.sqrt qr * Real.log qr) := by ring
    rw [hsimp] at hprod
    exact hprod.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

private lemma regime3_abel_lb {qr : ℝ} (hq_r : (200000000 : ℝ) ≤ qr) :
    (874 / 1000 : ℝ) / (Real.sqrt qr * Real.log qr) ≤
      abelS2LB ((143 / 100 : ℝ) * Real.sqrt qr) qr := by
  have hq_pos : 0 < qr := by linarith
  have hsq_pos : 0 < Real.sqrt qr := Real.sqrt_pos.mpr hq_pos
  obtain ⟨_, _, _, hlogq_ge⟩ := regime3_base_bounds hq_r
  have hlogq_pos : 0 < Real.log qr := by linarith
  have hmain := regime3_abel_main hq_r rfl
  have hinterr := regime3_abel_interr_bd hq_r rfl
  obtain ⟨hbdq, hbdy⟩ := regime3_abel_bd_q_and_y hq_r rfl
  unfold abelS2LB
  dsimp only
  have hcoef : (874 / 1000 : ℝ) ≤ (1 - 1 / (95 / 10 : ℝ)) * (1 / ((143 / 100 : ℝ) * (523 / 1000 : ℝ))) -
      1 / 14142 - 236 / 1000 - 1 / 1000 - 85 / 1000 := by norm_num
  have hdiv := div_le_div_of_nonneg_right hcoef (by positivity : 0 ≤ Real.sqrt qr * Real.log qr)
  have hsub_eq :
      ((1 - 1 / (95 / 10 : ℝ)) * (1 / ((143 / 100 : ℝ) * (523 / 1000 : ℝ))) -
          1 / 14142 - 236 / 1000 - 1 / 1000 - 85 / 1000) / (Real.sqrt qr * Real.log qr) =
        (1 - 1 / (95 / 10 : ℝ)) * (1 / ((143 / 100 : ℝ) * (523 / 1000 : ℝ))) /
            (Real.sqrt qr * Real.log qr) -
          (1 / 14142 : ℝ) / (Real.sqrt qr * Real.log qr) -
          (236 / 1000 : ℝ) / (Real.sqrt qr * Real.log qr) -
          (1 / 1000 : ℝ) / (Real.sqrt qr * Real.log qr) -
          (85 / 1000 : ℝ) / (Real.sqrt qr * Real.log qr) := by ring
  linarith

/-- **Regime 3 ($q \ge 200{,}000{,}000$)**: under `RiemannHypothesis`, every colossally abundant
number `N ≥ 720720` with `200000000 ≤ N.greatestPrimeFactor` satisfies
`N.robinQuotient < Real.exp Real.eulerMascheroniConstant`. -/
theorem robinQuotient_lt_exp_gamma_of_regime3 (hRH : RiemannHypothesis) {N : ℕ}
    (hca : N.IsColossallyAbundant) (hN : 720720 ≤ N)
    (hq : 200000000 ≤ N.greatestPrimeFactor) :
    N.robinQuotient < Real.exp Real.eulerMascheroniConstant := by
  set q := N.greatestPrimeFactor
  set q' := Nat.nextPrime q
  set qr : ℝ := (q : ℝ)
  have hq_r : (200000000 : ℝ) ≤ qr := by
    change (200000000 : ℝ) ≤ (q : ℝ)
    exact Nat.cast_le.mpr hq
  have hq_pos : 0 < qr := by linarith
  have hq100k : 100000 ≤ q := by omega
  have hq10k : 10000 ≤ q := by omega
  obtain ⟨hq14_ge, hsq_ge, hq12_ge, _⟩ := regime3_base_bounds hq_r
  obtain ⟨_, hqr_34, hqr_mul_14⟩ := regime3_qr_splits hq_pos
  obtain ⟨_, hpsi⟩ := regime3_psi_bounds hq_r
  have hsq_pos : 0 < Real.sqrt qr := Real.sqrt_pos.mpr hq_pos
  have hq13_pos : 0 < qr ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hq_pos _
  have hq34_pos : 0 < qr ^ ((3 : ℝ) / 4) := by positivity
  -- Bound `q' + 1 ≤ Bp + 1` with `Bp = 1.01 * qr`
  set Bp : ℝ := (101 / 100 : ℝ) * qr
  have hq'_rh := nextPrime_le_of_rh hRH hq10k
  have hq'_le_Bp : (q' : ℝ) ≤ Bp := by
    change (q' : ℝ) ≤ (101 / 100 : ℝ) * qr
    have hpsi_frac : psiErrRH qr ≤ (44 / 100 : ℝ) * qr / 118 := by
      rw [le_div_iff₀ (by norm_num)]
      calc psiErrRH qr * 118 ≤ (44 / 100 : ℝ) * qr ^ ((3 : ℝ) / 4) * 118 := by linarith
        _ ≤ (44 / 100 : ℝ) * (qr ^ ((3 : ℝ) / 4) * qr ^ ((1 : ℝ) / 4)) := by
          nlinarith [mul_le_mul_of_nonneg_left hq14_ge hq34_pos.le]
        _ = (44 / 100 : ℝ) * qr := by rw [← hqr_mul_14]
    have hsq_frac : Real.sqrt qr ≤ qr / 14142 := by
      rw [le_div_iff₀ (by norm_num)]
      calc Real.sqrt qr * 14142 ≤ Real.sqrt qr * Real.sqrt qr :=
            mul_le_mul_of_nonneg_left hsq_ge hsq_pos.le
        _ = qr := Real.mul_self_sqrt hq_pos.le
    linarith
  have hBp_pos : 0 < Bp := by positivity
  have hq'_2q : (q' : ℝ) + 1 ≤ 2 * qr := by
    have hBp_eq : Bp = (101 / 100 : ℝ) * qr := rfl
    linarith
  have hBp1_le : Bp + 1 ≤ (10101 / 10000 : ℝ) * qr := by
    have hBp_eq : Bp = (101 / 100 : ℝ) * qr := rfl
    linarith
  -- Cutoffs `Y2 = 1.43 * sqrt qr`, `Y3 = 1.45 * qr^(1/3)`
  set Y2 : ℝ := (143 / 100 : ℝ) * Real.sqrt qr
  set Y3 : ℝ := (145 / 100 : ℝ) * qr ^ ((1 : ℝ) / 3)
  have hY2_ge : (20000 : ℝ) ≤ Y2 := by dsimp [Y2]; linarith
  have hY2_pos : 0 < Y2 := by linarith
  have hY2_le_qr : Y2 ≤ qr := by
    dsimp [Y2]
    nlinarith [Real.mul_self_sqrt hq_pos.le]
  have hY2_bound : Real.sqrt (2 * (Bp + 1)) ≤ Y2 := by
    apply sqrt_le_of_sq_ge hY2_pos.le
    have hY2_sq : Y2 ^ 2 = (143 / 100 : ℝ) ^ 2 * qr := by
      dsimp [Y2]; rw [mul_pow, Real.sq_sqrt hq_pos.le]
    linarith
  have hY2_q'_bound : Real.sqrt (2 * ((q' : ℝ) + 1)) ≤ Y2 :=
    (Real.sqrt_le_sqrt (by linarith)).trans hY2_bound
  have hY3_bound : (3 * (Bp + 1)) ^ ((1 : ℝ) / 3) ≤ Y3 := by
    apply rpow_inv_nat_le_of_le_pow (by positivity) (by positivity) (by norm_num)
    have hr3 : (qr ^ ((1 : ℝ) / 3)) ^ 3 = qr := by
      simpa using rpow_inv_nat_pow_eq (n := 3) hq_pos.le (by norm_num)
    have hpow : Y3 ^ 3 = (145 / 100 : ℝ) ^ 3 * qr := by
      dsimp [Y3]
      rw [mul_pow, hr3]
    rw [hpow]
    linarith
  -- Zero-calculus bound on `log (log Bp)` and `|log N - qr|`
  have hBp_ge10 : (10 : ℝ) < Bp := by dsimp [Bp]; linarith
  have hlogBp_gt1 : 1 < Real.log Bp := by
    have he1 : Real.exp 1 < Bp := (Real.exp_one_lt_d9.trans (by norm_num)).trans hBp_ge10
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) he1
  have hloglogBp_le : Real.log (Real.log Bp) ≤ (1212 / 100 : ℝ) * qr ^ ((1 : ℝ) / 12) := by
    have h1 : Real.log (Real.log Bp) ≤ Real.log Bp :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h2 : Real.log Bp = 12 * Real.log (Bp ^ ((1 : ℝ) / 12)) := by
      rw [Real.log_rpow hBp_pos]; ring
    have h3 : Real.log (Bp ^ ((1 : ℝ) / 12)) ≤ Bp ^ ((1 : ℝ) / 12) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hBp_pos _)).trans (by linarith)
    have h4 : Bp ^ ((1 : ℝ) / 12) ≤ (101 / 100 : ℝ) * qr ^ ((1 : ℝ) / 12) := by
      apply rpow_inv_nat_le_of_le_pow hBp_pos.le (by positivity) (by norm_num)
      have hr12 : (qr ^ ((1 : ℝ) / 12)) ^ 12 = qr := by
        simpa using rpow_inv_nat_pow_eq (n := 12) hq_pos.le (by norm_num)
      have hpow : ((101 / 100 : ℝ) * qr ^ ((1 : ℝ) / 12)) ^ 12 = (101 / 100 : ℝ) ^ 12 * qr := by
        rw [mul_pow, hr12]
      rw [hpow]
      have : (101 / 100 : ℝ) ≤ (101 / 100 : ℝ) ^ 12 := by norm_num
      dsimp [Bp]
      exact mul_le_mul_of_nonneg_right this hq_pos.le
    linarith
  have hcoarse := ca_log_sub_psi_le_coarse hca hN hq'_le_Bp hY2_bound hY3_bound hq'_2q
  have hq_512 : qr ^ ((1 : ℝ) / 3) * qr ^ ((1 : ℝ) / 12) * (584 : ℝ) ≤ qr ^ ((3 : ℝ) / 4) := by
    have hsum : qr ^ ((1 : ℝ) / 3) * qr ^ ((1 : ℝ) / 12) = qr ^ ((5 : ℝ) / 12) := by
      rw [← Real.rpow_add hq_pos]; norm_num
    have hsum2 : qr ^ ((5 : ℝ) / 12) * qr ^ ((1 : ℝ) / 3) = qr ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hq_pos]; norm_num
    rw [hsum]
    calc qr ^ ((5 : ℝ) / 12) * 584 ≤ qr ^ ((5 : ℝ) / 12) * qr ^ ((1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left hq12_ge (Real.rpow_nonneg hq_pos.le _)
      _ = qr ^ ((3 : ℝ) / 4) := hsum2
  have hY3_log_le : Y3 * (2 + Real.log (Real.log Bp)) ≤
      ((145 / 100 : ℝ) * (2 + 1212 / 100) / 584) * qr ^ ((3 : ℝ) / 4) := by
    have hq12_ge1 : 1 ≤ qr ^ ((1 : ℝ) / 12) := Real.one_le_rpow (by linarith) (by norm_num)
    have h2_le : 2 + Real.log (Real.log Bp) ≤ (2 + 1212 / 100 : ℝ) * qr ^ ((1 : ℝ) / 12) := by
      linarith
    have h1 : Y3 * (2 + Real.log (Real.log Bp)) ≤
        ((145 / 100 : ℝ) * qr ^ ((1 : ℝ) / 3)) * ((2 + 1212 / 100 : ℝ) * qr ^ ((1 : ℝ) / 12)) :=
      mul_le_mul_of_nonneg_left h2_le (by positivity)
    have h2 : ((145 / 100 : ℝ) * qr ^ ((1 : ℝ) / 3)) * ((2 + 1212 / 100 : ℝ) * qr ^ ((1 : ℝ) / 12)) =
        (145 / 100 : ℝ) * (2 + 1212 / 100) * (qr ^ ((1 : ℝ) / 3) * qr ^ ((1 : ℝ) / 12)) := by ring
    have h3 : qr ^ ((1 : ℝ) / 3) * qr ^ ((1 : ℝ) / 12) ≤ qr ^ ((3 : ℝ) / 4) / 584 := by
      rw [le_div_iff₀ (by norm_num)]; exact hq_512
    have h4 : (145 / 100 : ℝ) * (2 + 1212 / 100) * (qr ^ ((1 : ℝ) / 3) * qr ^ ((1 : ℝ) / 12)) ≤
        (145 / 100 : ℝ) * (2 + 1212 / 100) * (qr ^ ((3 : ℝ) / 4) / 584) :=
      mul_le_mul_of_nonneg_left h3 (by norm_num)
    linarith
  have hY2_le_34 : Y2 ≤ (143 / 100 : ℝ) * qr ^ ((3 : ℝ) / 4) / 118 := by
    have hsq_le : Real.sqrt qr ≤ qr ^ ((3 : ℝ) / 4) / 118 := by
      rw [le_div_iff₀ (by norm_num), hqr_34]
      exact mul_le_mul_of_nonneg_left hq14_ge hsq_pos.le
    have hY2_eq : Y2 = (143 / 100 : ℝ) * Real.sqrt qr := rfl
    linarith
  have hlogN_sub_psi : Real.log (N : ℝ) - Chebyshev.psi qr ≤ (55 / 1000 : ℝ) * qr ^ ((3 : ℝ) / 4) := by
    linarith
  have hN2 : 2 ≤ N := by omega
  have hpsi_le_logN : Chebyshev.psi qr ≤ Real.log (N : ℝ) := psi_le_log_of_ca hca hN2
  have hpsi_abs := abs_psi_sub_id_le_psiErrRH hRH (by linarith : (100 : ℝ) ≤ qr)
  have hlogN_sub_q_abs : |Real.log (N : ℝ) - qr| ≤ (495 / 1000 : ℝ) * qr ^ ((3 : ℝ) / 4) := by
    rw [abs_le] at hpsi_abs ⊢
    constructor <;> linarith
  -- Apply `regime3_lhs_le`, `regime3_abel_lb`, and `ca_robinQuotient_lt_exp_gamma_of_margin`
  have hLHS_le := regime3_lhs_le hq_r hlogN_sub_q_abs
  have habel_lb := regime3_abel_lb hq_r
  have hpref_ge : (4999 / 10000 : ℝ) ≤ 1 / 2 - 1 / (3 * (Y2 - 1)) := by
    have : 1 / (3 * (Y2 - 1)) ≤ 1 / (3 * 19999 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hpref_nn : 0 ≤ 1 / 2 - 1 / (3 * (Y2 - 1)) := by linarith
  have habel_sum := abelS2LB_le_sum_Ioc_inv_sq_of_rh hRH (by linarith : (100 : ℝ) ≤ Y2) hY2_le_qr
  rw [Nat.floor_natCast] at habel_sum
  have hRHS_abel : (43 / 100 : ℝ) / (Real.sqrt qr * Real.log qr) ≤
      (1 / 2 - 1 / (3 * (Y2 - 1))) * abelS2LB Y2 qr := by
    have hmult := mul_le_mul hpref_ge habel_lb (by positivity) (by linarith)
    have hnum : (43 / 100 : ℝ) ≤ (4999 / 10000 : ℝ) * (874 / 1000 : ℝ) := by norm_num
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ Real.sqrt qr * Real.log qr)
    have hmul_eq : (4999 / 10000 : ℝ) * ((874 / 1000 : ℝ) / (Real.sqrt qr * Real.log qr)) =
        (4999 / 10000 : ℝ) * (874 / 1000 : ℝ) / (Real.sqrt qr * Real.log qr) := by ring
    linarith
  have hlogq_pos : 0 < Real.log qr := by
    obtain ⟨_, _, _, hl⟩ := regime3_base_bounds hq_r
    linarith
  have hstrict : (39 / 100 : ℝ) / (Real.sqrt qr * Real.log qr) <
      (43 / 100 : ℝ) / (Real.sqrt qr * Real.log qr) :=
    div_lt_div_of_pos_right (by norm_num) (mul_pos hsq_pos hlogq_pos)
  have hmargin :
      (1 / 2 : ℝ) * (Real.log (N : ℝ) - qr) ^ 2 * mertensWeight (min qr (Real.log (N : ℝ))) +
          mertensPsiTailUB qr <
        (1 / 2 - 1 / (3 * (Y2 - 1))) *
          ∑ p ∈ (Nat.primesLE q).filter (fun p : ℕ ↦ Y2 < (p : ℝ)), 1 / (p : ℝ) ^ 2 := by
    have hsum_le := mul_le_mul_of_nonneg_left habel_sum hpref_nn
    linarith
  exact ca_robinQuotient_lt_exp_gamma_of_margin hRH hca hN hq100k hY2_q'_bound hY2_le_qr hmargin

/-! ### 2. Robin's Inequality and Equivalence to `RiemannHypothesis` -/

/-- Under `RiemannHypothesis`, every colossally abundant number `N > 5040` satisfies
`N.robinQuotient < Real.exp Real.eulerMascheroniConstant`. -/
theorem robinQuotient_lt_exp_gamma_of_ca_of_rh (hRH : RiemannHypothesis) {N : ℕ}
    (hca : N.IsColossallyAbundant) (hN : 5040 < N) :
    N.robinQuotient < Real.exp Real.eulerMascheroniConstant := by
  rcases Nat.le_55440_or_720720_le_of_isColossallyAbundant hca with hle | hge
  · exact Nat.robinQuotient_lt_exp_gamma_of_Ioo_5040_55440 hN hle
  · have hN2 : 2 ≤ N := by omega
    have hq13 : 13 ≤ N.greatestPrimeFactor :=
      thirteen_le_greatestPrimeFactor_of_ca_ge_720720 hca hge
    have hq_pr : N.greatestPrimeFactor.Prime := Nat.greatestPrimeFactor_prime hN2
    rcases eq_or_lt_of_le hq13 with h13 | hgt13
    · exact robinQuotient_lt_exp_gamma_of_regime0 hca hge h13.symm
    · have h17 : 17 ≤ N.greatestPrimeFactor := by
        by_contra hlt
        have hcase : N.greatestPrimeFactor = 14 ∨ N.greatestPrimeFactor = 15 ∨
            N.greatestPrimeFactor = 16 := by omega
        rcases hcase with h14 | h15 | h16
        · rw [h14] at hq_pr; exact absurd hq_pr (by decide)
        · rw [h15] at hq_pr; exact absurd hq_pr (by decide)
        · rw [h16] at hq_pr; exact absurd hq_pr (by decide)
      rcases le_or_gt N.greatestPrimeFactor 100000 with hle100k | hgt100k
      · exact robinQuotient_lt_exp_gamma_of_regime1 hca hge h17 hle100k
      · rcases le_or_gt N.greatestPrimeFactor 200000000 with hle200m | hgt200m
        · exact robinQuotient_lt_exp_gamma_of_regime2 hRH hca hge hgt100k.le hle200m
        · exact robinQuotient_lt_exp_gamma_of_regime3 hRH hca hge hgt200m.le

/-- **Robin's quotient inequality under RH**: for all `n > 5040`,
`G(n) = σ(n) / (n log log n) < e^γ`. -/
theorem robinQuotient_lt_exp_gamma_of_rh (hRH : RiemannHypothesis) {n : ℕ} (hn : 5040 < n) :
    n.robinQuotient < Real.exp Real.eulerMascheroniConstant :=
  Nat.forall_gt_5040_robinQuotient_lt_exp_gamma_iff_ca.mpr
    (fun _ hca hgt ↦ robinQuotient_lt_exp_gamma_of_ca_of_rh hRH hca hgt) n hn

private lemma mul_log_log_pos_of_gt_four {n : ℕ} (hn : 4 ≤ n) :
    0 < (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    have he1 : Real.exp 1 < (n : ℝ) := by
      have : (n : ℝ) ≥ 4 := by exact_mod_cast hn
      linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) he1
  exact mul_pos hn_pos (Real.log_pos hlog_gt1)

/-- **Robin's inequality under RH**: for every integer `n > 5040`,
`σ(n) < e^γ n log log n`. -/
theorem robin_inequality_of_rh (hRH : RiemannHypothesis) {n : ℕ} (hn : 5040 < n) :
    ((σ 1 n : ℕ) : ℝ) < Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  have hq := robinQuotient_lt_exp_gamma_of_rh hRH hn
  rw [Nat.robinQuotient_eq_sigma_div, div_lt_iff₀ (mul_log_log_pos_of_gt_four (by omega))] at hq
  nlinarith

/-- **Ramanujan's positivity criterion under RH**: for every integer `n > 5040`,
`0 < n.ramanujanT`. -/
theorem ramanujanT_pos_of_rh (hRH : RiemannHypothesis) {n : ℕ} (hn : 5040 < n) :
    0 < n.ramanujanT :=
  (Nat.ramanujanT_pos_iff (by omega)).mpr (robinQuotient_lt_exp_gamma_of_rh hRH hn)

/-- **Robin's quotient equivalence**: `∀ n > 5040, G(n) < e^γ` if and only if
`RiemannHypothesis`. -/
theorem robinQuotient_iff_riemannHypothesis :
    (∀ n : ℕ, 5040 < n → n.robinQuotient < Real.exp Real.eulerMascheroniConstant) ↔
      RiemannHypothesis := by
  refine ⟨fun hRobin ↦ ?_, fun hRH _ hn ↦ robinQuotient_lt_exp_gamma_of_rh hRH hn⟩
  by_contra hNRH
  obtain ⟨n, _, hn_ge, hgt⟩ := PaperLib.ArithmeticFunction.exists_ca_robinQuotient_gt_of_not_rh hNRH 5041
  exact lt_asymm hgt (hRobin n (by omega))

/-- **Robin's theorem (1984)**: the Riemann Hypothesis is equivalent to
`σ(n) < e^γ n log log n` for all integers `n > 5040`. -/
theorem robin_iff_riemannHypothesis :
    (∀ n : ℕ, 5040 < n →
        ((σ 1 n : ℕ) : ℝ) < Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ))) ↔
      RiemannHypothesis := by
  rw [← robinQuotient_iff_riemannHypothesis]
  refine ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · rw [Nat.robinQuotient_eq_sigma_div, div_lt_iff₀ (mul_log_log_pos_of_gt_four (by omega))]
    nlinarith [h n hn]
  · have hq := h n hn
    rw [Nat.robinQuotient_eq_sigma_div, div_lt_iff₀ (mul_log_log_pos_of_gt_four (by omega))] at hq
    nlinarith

/-- **Ramanujan–Robin equivalence**: `∀ n > 5040, 0 < n.ramanujanT` if and only if
`RiemannHypothesis`. -/
theorem ramanujanT_iff_riemannHypothesis :
    (∀ n : ℕ, 5040 < n → 0 < n.ramanujanT) ↔ RiemannHypothesis := by
  rw [← robinQuotient_iff_riemannHypothesis]
  refine ⟨fun h n hn ↦ (Nat.ramanujanT_pos_iff (by omega)).mp (h n hn),
    fun h n hn ↦ (Nat.ramanujanT_pos_iff (by omega)).mpr (h n hn)⟩

/-- **Sharpness at `n = 5040`**: Robin's inequality fails at `n = 5040`, where
`e^γ · 5040 · log log 5040 < σ(5040)`. -/
theorem robin_sharp_at_5040 :
    Real.exp Real.eulerMascheroniConstant * (5040 : ℝ) * Real.log (Real.log (5040 : ℝ)) <
      ((σ 1 5040 : ℕ) : ℝ) := by
  have h := Nat.exp_eulerMascheroniConstant_lt_robinQuotient_5040
  rw [Nat.robinQuotient_eq_sigma_div, lt_div_iff₀ (mul_log_log_pos_of_gt_four (by omega))] at h
  rw [Nat.cast_ofNat, ← mul_assoc] at h
  exact h

end MathPapers.RobinLagariasDivisorBounds
