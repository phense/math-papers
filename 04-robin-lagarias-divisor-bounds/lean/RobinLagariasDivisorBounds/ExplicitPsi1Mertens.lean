module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PerronKernel
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSum
public import PaperLib.NumberTheory.LSeries.ChebyshevPsi1
public import PaperLib.NumberTheory.ColossallyAbundant.RobinClasses
public import TauCeti.NumberTheory.Mertens

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.RamanujanSoldner

/-!
# Explicit Conditional Bounds for $\psi_1$, $\psi$, $H_\psi$, Concavity, and $\sum p^{-2}$

This module establishes purely standard-axiom RH-conditional analytic bounds starting from
`PaperLib.LSeries.chebyshev_psi1_explicit_formula` and `TauCeti`'s Mertens identity for
`ArithmeticFunction.vonMangoldt`:

- `abs_psi1_sub_half_sq_le_psi1ErrRH`: explicit $O(x^{3/2})$ error bound on $\psi_1(x) - x^2/2$
  using Hadamard's zero sum $\sum_\rho |\rho|^{-2} = 2 + \gamma - \log(4\pi) = \tau$.
- `abs_psi_sub_id_le_psiErrRH`: explicit $O(x^{3/4})$ bound on $|\psi(x) - x|$ for $x \ge 100$.
- `nextPrime_le_of_rh`: explicit prime gap upper bound under RH for $q \ge 10^4$.
- `sum_vonMangoldt_sub_log_log_sub_gamma_eq` & `abs_mertensPsiTail_le_of_rh`: exact
  Stieltjes–Abel representation and 1-step IBP bound for $H_\psi(q)$.
- `concavity_error_le_half`: sharp factor-$1/2$ convexity bound for $\log\log$.
- `abelS2LB_le_sum_Ioc_inv_sq_of_rh`: explicit RH lower bound on $\sum_{y < p \le q} p^{-2}$.
- `log_two_gt_1T`, `log_two_lt_1T`, `eulerMascheroni_gt_577215`: certified numeric constants.
-/

open Filter Finset MeasureTheory Real
open scoped ArithmeticFunction.vonMangoldt Interval Topology

public section

namespace MathPapers.RobinLagariasDivisorBounds

/-! ### 1. Numeric Constants (`log 2`, `log(2π)`, `logDeriv ζ (-1)`, and `γ`) -/

private def atanh13Sum : ℕ → ℚ
  | 0 => 0
  | n + 1 => atanh13Sum n + (1 / 3 : ℚ) ^ (2 * n + 1) / (2 * (n : ℚ) + 1)

private lemma atanh13Sum_eq (n : ℕ) :
    (∑ i ∈ Finset.range n, (1 / 3 : ℝ) ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) = (atanh13Sum n : ℝ) := by
  induction n with
  | zero => simp [atanh13Sum]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, atanh13Sum, Rat.cast_add, Rat.cast_div, Rat.cast_pow]
    push_cast
    rfl

/-- 12-digit lower bound `0.693147180559 ≤ Real.log 2` via the `atanh(1/3)` series. -/
theorem log_two_gt_1T : (693147180559 : ℝ) / 10 ^ 12 ≤ Real.log 2 := by
  have hdiv : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = 2 := by norm_num
  have h := Real.sum_range_le_log_div (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 12
  rw [hdiv, atanh13Sum_eq] at h
  have hrat : (693147180559 : ℚ) / 10 ^ 12 ≤ 2 * atanh13Sum 12 := by
    norm_num [atanh13Sum]
  have hval : (693147180559 : ℝ) / 10 ^ 12 ≤ 2 * (atanh13Sum 12 : ℝ) := by
    have hc := Rat.cast_le (K := ℝ).mpr hrat
    push_cast at hc
    exact hc
  linarith

/-- 12-digit upper bound `Real.log 2 ≤ 0.693147180560` via the `atanh(1/3)` series. -/
theorem log_two_lt_1T : Real.log 2 ≤ (693147180560 : ℝ) / 10 ^ 12 := by
  have hdiv : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = 2 := by norm_num
  have h := Real.log_div_le_sum_range_add (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 14
  rw [hdiv, atanh13Sum_eq] at h
  have hrat : 2 * (atanh13Sum 14 + (1 / 3 : ℚ) ^ (2 * 14 + 1) / (1 - (1 / 3 : ℚ) ^ 2)) ≤
      (693147180560 : ℚ) / 10 ^ 12 := by
    norm_num [atanh13Sum]
  have hval : 2 * ((atanh13Sum 14 : ℝ) +
      (1 / 3 : ℝ) ^ (2 * 14 + 1) / (1 - (1 / 3 : ℝ) ^ 2)) ≤ (693147180560 : ℝ) / 10 ^ 12 := by
    have hc := Rat.cast_le (K := ℝ).mpr hrat
    push_cast at hc
    exact hc
  linarith

/-- Upper bound `Real.log (2 * π) < 184 / 100`. -/
theorem log_two_pi_lt : Real.log (2 * Real.pi) < (184 / 100 : ℝ) := by
  have hpi : 2 * Real.pi < (4 : ℝ) * (3927 / 2500 : ℝ) := by
    have := Real.pi_lt_d4
    linarith
  have hlog_lt : Real.log (2 * Real.pi) < Real.log ((4 : ℝ) * (3927 / 2500 : ℝ)) :=
    Real.log_lt_log (by positivity [Real.pi_pos]) hpi
  have h4 : Real.log ((4 : ℝ) * (3927 / 2500 : ℝ)) =
      2 * Real.log 2 + Real.log (3927 / 2500 : ℝ) := by
    rw [Real.log_mul (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
      Real.log_pow]
    norm_num
  have hdiv : (1 + (1427 / 6427 : ℝ)) / (1 - (1427 / 6427 : ℝ)) = (3927 / 2500 : ℝ) := by norm_num
  have hser := Real.log_div_le_sum_range_add (x := (1427 / 6427 : ℝ))
    (by norm_num) (by norm_num) 5
  rw [hdiv] at hser
  have hnum : 2 * ((∑ i ∈ Finset.range 5, (1427 / 6427 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) +
      (1427 / 6427 : ℝ) ^ (2 * 5 + 1) / (1 - (1427 / 6427 : ℝ) ^ 2)) < (453 / 1000 : ℝ) := by
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero]
  have hlog2 := Real.log_two_lt_d9
  linarith

/-- Explicit bound `|(logDeriv riemannZeta (-1)).re| ≤ 17` from `PerronKernel`. -/
theorem abs_logDeriv_zeta_neg_one_re_le : |(logDeriv riemannZeta (-1 : ℂ)).re| ≤ 17 := by
  have h0 := Complex.norm_neg_logDeriv_riemannZeta_neg_one_le 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero, abs_zero, zero_add] at h0
  rw [norm_neg] at h0
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  exact (Complex.abs_re_le_norm _).trans (h0.trans (by linarith))

/-- Sharp 6-digit lower bound `0.577215 < Real.eulerMascheroniConstant`. -/
theorem eulerMascheroni_gt_577215 : (577215 : ℝ) / 10 ^ 6 < Real.eulerMascheroniConstant := by
  linarith [Real.eulerMascheroniConstant_gt_d6]

/-! ### 2. Explicit $\psi_1$, $\psi$, and Next-Prime Bounds Under RH -/

/-- Explicit RH upper bound on `|ψ₁(t) - t²/2|` for `t ≥ 2`. -/
@[expose] noncomputable def psi1ErrRH (t : ℝ) : ℝ :=
  (47 / 1000 : ℝ) * t ^ ((3 : ℝ) / 2) + (184 / 100 : ℝ) * t + 18

/-- Explicit RH upper bound on `|ψ(u) - u|` for `u ≥ 100`. -/
@[expose] noncomputable def psiErrRH (u : ℝ) : ℝ :=
  2 * Real.sqrt (psi1ErrRH u) + (94 / 1000 : ℝ) * Real.sqrt u + (184 / 100 : ℝ)

theorem psi1ErrRH_pos {t : ℝ} (ht : 0 ≤ t) : 0 < psi1ErrRH t := by
  unfold psi1ErrRH
  have h1 : 0 ≤ (47 / 1000 : ℝ) * t ^ ((3 : ℝ) / 2) := by positivity
  have h2 : 0 ≤ (184 / 100 : ℝ) * t := by positivity
  linarith

theorem psi1ErrRH_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    psi1ErrRH a ≤ psi1ErrRH b := by
  unfold psi1ErrRH
  have hpow : a ^ ((3 : ℝ) / 2) ≤ b ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow ha hab (by norm_num)
  linarith

theorem psiErrRH_pos {u : ℝ} (_hu : 0 ≤ u) : 0 < psiErrRH u := by
  unfold psiErrRH
  have h1 : 0 ≤ Real.sqrt (psi1ErrRH u) := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg _
  linarith

theorem psiErrRH_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    psiErrRH a ≤ psiErrRH b := by
  unfold psiErrRH
  have h1 : Real.sqrt (psi1ErrRH a) ≤ Real.sqrt (psi1ErrRH b) :=
    Real.sqrt_le_sqrt (psi1ErrRH_mono ha hab)
  have h2 : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  linarith

private lemma psi1ErrRH_le_half_rpow {u : ℝ} (hu : 100 ≤ u) :
    psi1ErrRH u ≤ (1 / 2 : ℝ) * u ^ ((3 : ℝ) / 2) := by
  have hu_pos : 0 < u := by linarith
  have hrpow : u ^ ((3 : ℝ) / 2) = u * Real.sqrt u := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hu_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have h100 : Real.sqrt 100 = 10 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  have hsq : 10 ≤ Real.sqrt u := h100 ▸ Real.sqrt_le_sqrt hu
  have hsq_eq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
  have h10_u : 10 * Real.sqrt u ≤ u := by nlinarith
  unfold psi1ErrRH
  rw [hrpow]
  nlinarith [sq_nonneg (Real.sqrt u - 10)]

private lemma psiErrRH_le_two_rpow {u : ℝ} (hu : 100 ≤ u) :
    psiErrRH u ≤ 2 * u ^ ((3 : ℝ) / 4) := by
  have hu_pos : 0 < u := by linarith
  have hE1 : psi1ErrRH u ≤ (1 / 2 : ℝ) * u ^ ((3 : ℝ) / 2) := psi1ErrRH_le_half_rpow hu
  have hpow_sq : u ^ ((3 : ℝ) / 2) = (u ^ ((3 : ℝ) / 4)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num
  have hsqE : Real.sqrt (psi1ErrRH u) ≤ (75 / 100 : ℝ) * u ^ ((3 : ℝ) / 4) := by
    have h1 : Real.sqrt (psi1ErrRH u) ≤ Real.sqrt ((1 / 2 : ℝ) * u ^ ((3 : ℝ) / 2)) :=
      Real.sqrt_le_sqrt hE1
    have hhalf : Real.sqrt (1 / 2 : ℝ) ≤ (75 / 100 : ℝ) := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    rw [hpow_sq, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (Real.rpow_nonneg hu_pos.le _)] at h1
    nlinarith [Real.rpow_nonneg hu_pos.le ((3 : ℝ) / 4)]
  have hrt : Real.sqrt u ≤ u ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h10_le : (10 : ℝ) ≤ u ^ ((3 : ℝ) / 4) := by
    have h100 : Real.sqrt 100 = 10 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    have hsq : 10 ≤ Real.sqrt u := h100 ▸ Real.sqrt_le_sqrt hu
    linarith
  unfold psiErrRH
  linarith

/-- Under `RiemannHypothesis`, `∑' i, ‖ζZeroVal i‖⁻² = Complex.ramanujanTau`. -/
theorem tsum_inv_norm_sq_zetaZeroVal_eq_ramanujanTau_of_rh (hRH : RiemannHypothesis) :
    (∑' i : Complex.ZetaZeroIdx, (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹) = Complex.ramanujanTau := by
  have hterm : ∀ i : Complex.ZetaZeroIdx,
      (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ = 2 * ((Complex.zetaZeroVal i)⁻¹).re := by
    intro i
    have hre : (Complex.zetaZeroVal i).re = 1 / 2 := Complex.zetaZeroVal_re_eq_half_of_rh hRH i
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq, hre]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, Complex.tsum_re_inv_zetaZeroVal, Complex.ramanujanTau_def]
  ring

/-- Explicit RH bound `|ψ₁(t) - t²/2| ≤ psi1ErrRH t` for all `t ≥ 2`. -/
theorem abs_psi1_sub_half_sq_le_psi1ErrRH (hRH : RiemannHypothesis) {t : ℝ} (ht : 2 ≤ t) :
    |(∫ s in (0 : ℝ)..t, Chebyshev.psi s) - t ^ 2 / 2| ≤ psi1ErrRH t := by
  have ht_pos : 0 < t := by linarith
  have ht1 : 1 < t := by linarith
  rw [PaperLib.LSeries.chebyshev_psi1_explicit_formula ht1]
  have hzero_le : ‖∑' i : Complex.ZetaZeroIdx,
      ((t : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
        (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))‖ ≤
      Complex.ramanujanTau * t ^ ((3 : ℝ) / 2) := by
    have hnorm := norm_tsum_le_tsum_norm (PaperLib.LSeries.summable_psi1_zeroTerm ht_pos).norm
    have hterm : ∀ i : Complex.ZetaZeroIdx,
        ‖((t : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
          (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))‖ ≤
        t ^ ((3 : ℝ) / 2) * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := by
      intro i
      have hre : (Complex.zetaZeroVal i).re = 1 / 2 := Complex.zetaZeroVal_re_eq_half_of_rh hRH i
      have hcpow : ‖(t : ℂ) ^ (Complex.zetaZeroVal i + 1)‖ = t ^ ((3 : ℝ) / 2) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        simp [hre]; norm_num
      rw [norm_div, hcpow, div_eq_mul_inv]
      have hnorm_pos : 0 < ‖Complex.zetaZeroVal i‖ :=
        norm_pos_iff.mpr (Complex.zetaZeroVal_ne_zero i)
      have hinv : (‖Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1)‖)⁻¹ ≤
          (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := by
        rw [norm_mul, sq]
        exact inv_anti₀ (mul_pos hnorm_pos hnorm_pos)
          (mul_le_mul_of_nonneg_left (PaperLib.LSeries.norm_zetaZeroVal_le_norm_add_one i)
            hnorm_pos.le)
      exact mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg ht_pos.le _)
    have htsum := (PaperLib.LSeries.summable_psi1_zeroTerm ht_pos).norm.tsum_le_tsum hterm
      (Complex.summable_zetaZeroVal_inv_norm_sq.mul_left _)
    rw [tsum_mul_left, tsum_inv_norm_sq_zetaZeroVal_eq_ramanujanTau_of_rh hRH, mul_comm] at htsum
    exact hnorm.trans htsum
  have hre_le : |(∑' i : Complex.ZetaZeroIdx,
      ((t : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
        (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re| ≤
      (47 / 1000 : ℝ) * t ^ ((3 : ℝ) / 2) := by
    have htau := Complex.ramanujanTau_lt
    have hrpow_nn : 0 ≤ t ^ ((3 : ℝ) / 2) := Real.rpow_nonneg ht_pos.le _
    exact (Complex.abs_re_le_norm _).trans
      (hzero_le.trans (mul_le_mul_of_nonneg_right htau.le hrpow_nn))
  have htriv : |1 / 2 * Real.log ((t + 1) / (t - 1)) + t / 2 * Real.log (1 - t⁻¹ ^ 2)| ≤ 1 := by
    have h1 := PaperLib.LSeries.abs_trivialZeroTerm_le ht
    have h2 : 2 / t ≤ 1 := by rw [div_le_one ht_pos]; exact ht
    linarith
  have hlog2pi : |t * Real.log (2 * Real.pi)| ≤ (184 / 100 : ℝ) * t := by
    have hpos : 0 < t * Real.log (2 * Real.pi) :=
      mul_pos ht_pos (Real.log_pos (by linarith [Real.pi_gt_three]))
    rw [abs_of_pos hpos]
    linarith [mul_le_mul_of_nonneg_left log_two_pi_lt.le ht_pos.le]
  have hzeta := abs_logDeriv_zeta_neg_one_re_le
  have hsimp : t ^ 2 / 2 -
      (∑' i : Complex.ZetaZeroIdx,
        ((t : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
          (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re -
      t * Real.log (2 * Real.pi) + (logDeriv riemannZeta (-1)).re -
      (1 / 2 * Real.log ((t + 1) / (t - 1)) + t / 2 * Real.log (1 - t⁻¹ ^ 2)) - t ^ 2 / 2 =
      -(∑' i : Complex.ZetaZeroIdx,
        ((t : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
          (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re -
      t * Real.log (2 * Real.pi) + (logDeriv riemannZeta (-1)).re -
      (1 / 2 * Real.log ((t + 1) / (t - 1)) + t / 2 * Real.log (1 - t⁻¹ ^ 2)) := by ring
  rw [hsimp, abs_le]
  rw [abs_le] at hre_le hlog2pi hzeta htriv
  unfold psi1ErrRH
  constructor <;> linarith

/-- Explicit RH bound `|ψ(u) - u| ≤ psiErrRH u` for all `u ≥ 100`. -/
theorem abs_psi_sub_id_le_psiErrRH (hRH : RiemannHypothesis) {u : ℝ} (hu : 100 ≤ u) :
    |Chebyshev.psi u - u| ≤ psiErrRH u := by
  have hu_pos : 0 < u := by linarith
  have hsu_ge10 : 10 ≤ Real.sqrt u := by
    have h100 : Real.sqrt 100 = 10 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    rw [← h100]; exact Real.sqrt_le_sqrt hu
  have hsu_sq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
  have hrpow_u : u ^ ((3 : ℝ) / 2) = u * Real.sqrt u := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hu_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hE1_le : 36 * psi1ErrRH u ≤ u ^ 2 := by
    unfold psi1ErrRH
    rw [hrpow_u]
    nlinarith [sq_nonneg (Real.sqrt u - 10)]
  set h : ℝ := 2 * Real.sqrt (psi1ErrRH u)
  have hE1_pos : 0 < psi1ErrRH u := psi1ErrRH_pos hu_pos.le
  have hh_pos : 0 < h := mul_pos two_pos (Real.sqrt_pos.mpr hE1_pos)
  have hh_sq : h ^ 2 = 4 * psi1ErrRH u := by
    dsimp [h]
    rw [mul_pow, Real.sq_sqrt hE1_pos.le]
    ring
  have hh_le_third : h ≤ u / 3 := by
    rw [← abs_of_pos hh_pos, ← abs_of_pos (div_pos hu_pos three_pos), ← sq_le_sq]
    rw [hh_sq, div_pow]
    linarith
  have huh_ge2 : 2 ≤ u - h := by linarith
  have huh_sq_le : Real.sqrt (u + h) ≤ (4 / 3 : ℝ) * Real.sqrt u := by
    have h9u : u + h ≤ (4 / 3 : ℝ) ^ 2 * u := by linarith
    have := Real.sqrt_le_sqrt h9u
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)] at this
    exact this
  have hstep_diff : ∀ a b : ℝ, 2 ≤ a → a < b →
      |((∫ t in a..b, Chebyshev.psi t) / (b - a)) - (a + b) / 2| ≤
        (psi1ErrRH b + psi1ErrRH a) / (b - a) := by
    intro a b ha hab
    have hba : 0 < b - a := sub_pos.mpr hab
    have ha_pos : 0 < a := by linarith
    have hb_ge2 : 2 ≤ b := by linarith
    have hint : ∫ t in a..b, Chebyshev.psi t =
        (∫ t in (0 : ℝ)..b, Chebyshev.psi t) - (∫ t in (0 : ℝ)..a, Chebyshev.psi t) :=
      (intervalIntegral.integral_interval_sub_left
        (PaperLib.LSeries.intervalIntegrable_psi 0 b)
        (PaperLib.LSeries.intervalIntegrable_psi 0 a)).symm
    rw [hint]
    have hb_err := abs_psi1_sub_half_sq_le_psi1ErrRH hRH hb_ge2
    have ha_err := abs_psi1_sub_half_sq_le_psi1ErrRH hRH ha
    have hident : ((∫ t in (0 : ℝ)..b, Chebyshev.psi t) -
          (∫ t in (0 : ℝ)..a, Chebyshev.psi t)) / (b - a) - (a + b) / 2 =
        (((∫ t in (0 : ℝ)..b, Chebyshev.psi t) - b ^ 2 / 2) -
          ((∫ t in (0 : ℝ)..a, Chebyshev.psi t) - a ^ 2 / 2)) / (b - a) := by
      field_simp [hba.ne']
      ring
    rw [hident, abs_div, abs_of_pos hba]
    exact div_le_div_of_nonneg_right
      ((abs_sub _ _).trans (add_le_add hb_err ha_err)) hba.le
  -- Upper bound via `[u, u + h]`:
  have hψ_le : Chebyshev.psi u - u ≤ psiErrRH u := by
    have hmono_int : Chebyshev.psi u ≤ (∫ t in u..(u + h), Chebyshev.psi t) / h := by
      have h1 : ∫ _ in u..(u + h), Chebyshev.psi u ≤ ∫ t in u..(u + h), Chebyshev.psi t := by
        refine intervalIntegral.integral_mono_on (by linarith : u ≤ u + h) intervalIntegrable_const
          (PaperLib.LSeries.intervalIntegrable_psi u (u + h)) fun t ht ↦ ?_
        exact Chebyshev.psi_mono ht.1
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h1
      exact (le_div_iff₀ hh_pos).mpr (by linarith)
    have hbd := hstep_diff u (u + h) (by linarith) (by linarith)
    rw [add_sub_cancel_left] at hbd
    have hbd_up := (abs_le.mp hbd).2
    have hE1_diff : (psi1ErrRH (u + h) + psi1ErrRH u) / h =
        2 * psi1ErrRH u / h + (psi1ErrRH (u + h) - psi1ErrRH u) / h := by
      ring
    have h2E : h / 2 + 2 * psi1ErrRH u / h = 2 * Real.sqrt (psi1ErrRH u) := by
      have hh0 : h ≠ 0 := hh_pos.ne'
      field_simp
      linarith [hh_sq]
    have hExcess : (psi1ErrRH (u + h) - psi1ErrRH u) / h ≤
        (94 / 1000 : ℝ) * Real.sqrt u + (184 / 100 : ℝ) := by
      set A : ℝ := Real.sqrt (u + h)
      set B : ℝ := Real.sqrt u
      have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
      have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
      have hB_le_A : B ≤ A := Real.sqrt_le_sqrt (by linarith)
      have hA2 : A ^ 2 = u + h := Real.sq_sqrt (by linarith)
      have hB2 : B ^ 2 = u := Real.sq_sqrt hu_pos.le
      have hAB_sum : A + B > 0 := by linarith [Real.sqrt_pos.mpr hu_pos]
      have hh_eq : h = (A - B) * (A + B) := by nlinarith
      have hrpow_A : (u + h) ^ ((3 : ℝ) / 2) = A ^ 3 := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith),
          Real.rpow_one, ← Real.sqrt_eq_rpow]
        nlinarith [hA2]
      have hrpow_B : u ^ ((3 : ℝ) / 2) = B ^ 3 := by
        rw [hrpow_u]; nlinarith [hB2]
      have hcube : ((u + h) ^ ((3 : ℝ) / 2) - u ^ ((3 : ℝ) / 2)) / h =
          (A ^ 2 + A * B + B ^ 2) / (A + B) := by
        rw [hrpow_A, hrpow_B, hh_eq]
        have hAB_sub : A - B ≠ 0 := by
          intro hzero
          have : h = 0 := by rw [hh_eq, hzero, zero_mul]
          linarith
        field_simp [hAB_sum.ne', hAB_sub]
        ring
      have hdiv32 : (A ^ 2 + A * B + B ^ 2) / (A + B) ≤ (3 / 2 : ℝ) * A := by
        rw [div_le_iff₀ hAB_sum]
        nlinarith
      have hpow_le : (47 / 1000 : ℝ) * ((u + h) ^ ((3 : ℝ) / 2) - u ^ ((3 : ℝ) / 2)) / h ≤
          (94 / 1000 : ℝ) * B := by
        have hstep : (A ^ 2 + A * B + B ^ 2) / (A + B) ≤ (3 / 2 : ℝ) * ((4 / 3 : ℝ) * B) :=
          hdiv32.trans (by linarith [huh_sq_le])
        calc (47 / 1000 : ℝ) * ((u + h) ^ ((3 : ℝ) / 2) - u ^ ((3 : ℝ) / 2)) / h
            = (47 / 1000 : ℝ) * (((u + h) ^ ((3 : ℝ) / 2) - u ^ ((3 : ℝ) / 2)) / h) := by ring
          _ = (47 / 1000 : ℝ) * ((A ^ 2 + A * B + B ^ 2) / (A + B)) := by rw [hcube]
          _ ≤ (47 / 1000 : ℝ) * ((3 / 2 : ℝ) * ((4 / 3 : ℝ) * B)) :=
              mul_le_mul_of_nonneg_left hstep (by norm_num)
          _ = (94 / 1000 : ℝ) * B := by ring
      have hfull : (psi1ErrRH (u + h) - psi1ErrRH u) / h =
          (47 / 1000 : ℝ) * ((u + h) ^ ((3 : ℝ) / 2) - u ^ ((3 : ℝ) / 2)) / h + (184 / 100 : ℝ) := by
        unfold psi1ErrRH
        field_simp [hh_pos.ne']
        ring
      linarith
    have hmean_eq : (u + (u + h)) / 2 - u = h / 2 := by ring
    unfold psiErrRH
    linarith
  -- Lower bound via `[u - h, u]`:
  have hψ_ge : -psiErrRH u ≤ Chebyshev.psi u - u := by
    have hmono_int : (∫ t in (u - h)..u, Chebyshev.psi t) / h ≤ Chebyshev.psi u := by
      have h1 : ∫ t in (u - h)..u, Chebyshev.psi t ≤ ∫ _ in (u - h)..u, Chebyshev.psi u := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (PaperLib.LSeries.intervalIntegrable_psi (u - h) u) intervalIntegrable_const fun t ht ↦ ?_
        exact Chebyshev.psi_mono ht.2
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at h1
      exact (div_le_iff₀ hh_pos).mpr (by linarith)
    have hbd := hstep_diff (u - h) u huh_ge2 (by linarith)
    rw [sub_sub_cancel] at hbd
    have hbd_dn := (abs_le.mp hbd).1
    have hE1_mono : psi1ErrRH (u - h) ≤ psi1ErrRH u :=
      psi1ErrRH_mono (by linarith) (by linarith)
    have h2E : h / 2 + (psi1ErrRH u + psi1ErrRH (u - h)) / h ≤ 2 * Real.sqrt (psi1ErrRH u) := by
      have hh0 : h ≠ 0 := hh_pos.ne'
      have hnum : (psi1ErrRH u + psi1ErrRH (u - h)) / h ≤ 2 * psi1ErrRH u / h :=
        div_le_div_of_nonneg_right (by linarith) hh_pos.le
      have hEq : h / 2 + 2 * psi1ErrRH u / h = 2 * Real.sqrt (psi1ErrRH u) := by
        field_simp
        linarith [hh_sq]
      linarith
    have hsqrt_nn : 0 ≤ (94 / 1000 : ℝ) * Real.sqrt u + 184 / 100 := by positivity
    unfold psiErrRH
    linarith
  exact abs_le.mpr ⟨hψ_ge, hψ_le⟩

/-- Explicit RH upper bound on the next prime after `q` for `10000 ≤ q`. -/
theorem nextPrime_le_of_rh (hRH : RiemannHypothesis) {q : ℕ} (hq : 10000 ≤ q) :
    (Nat.nextPrime q : ℝ) ≤ (q : ℝ) + (23 / 10 : ℝ) * psiErrRH (q : ℝ) + 10 * Real.sqrt (q : ℝ) := by
  set x : ℝ := (q : ℝ) + (23 / 10 : ℝ) * psiErrRH (q : ℝ) + 10 * Real.sqrt (q : ℝ)
  have hq_r : (10000 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : 0 < (q : ℝ) := by linarith
  have hsq_ge100 : 100 ≤ Real.sqrt (q : ℝ) := by
    have h10000 : Real.sqrt 10000 = 100 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    rw [← h10000]; exact Real.sqrt_le_sqrt hq_r
  have hrpow_q : (q : ℝ) ^ ((3 : ℝ) / 2) = (q : ℝ) * Real.sqrt (q : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hq_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsq_eq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt hq_pos.le
  have h100_rt : 100 * Real.sqrt (q : ℝ) ≤ (q : ℝ) := by nlinarith
  have hE1_q : psi1ErrRH (q : ℝ) ≤ (66 / 100000 : ℝ) * (q : ℝ) ^ 2 := by
    unfold psi1ErrRH
    rw [hrpow_q]
    nlinarith [h100_rt, hsq_eq]
  have hsqrt_E1 : 2 * Real.sqrt (psi1ErrRH (q : ℝ)) ≤ (52 / 1000 : ℝ) * (q : ℝ) := by
    have hsq : Real.sqrt (psi1ErrRH (q : ℝ)) ≤ Real.sqrt ((26 / 1000 : ℝ) ^ 2 * (q : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
      Real.sqrt_sq hq_pos.le] at hsq
    linarith
  have hpsiErr_q : psiErrRH (q : ℝ) ≤ (54 / 1000 : ℝ) * (q : ℝ) := by
    unfold psiErrRH
    nlinarith [h100_rt]
  have hx_le : x ≤ (126 / 100 : ℝ) * (q : ℝ) := by
    dsimp [x]
    nlinarith [h100_rt]
  have hq_lt_x : (q : ℝ) < x := by
    dsimp [x]
    linarith [psiErrRH_pos hq_pos.le, Real.sqrt_pos.mpr hq_pos]
  by_contra hlt
  push Not at hlt
  -- Every prime `p ≤ x` satisfies `p ≤ q` (since `(Nat.nextPrime q : ℝ) > x`):
  have htheta_eq : Chebyshev.theta x = Chebyshev.theta (q : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE, Nat.floor_natCast]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [Nat.mem_primesLE]
    refine ⟨fun ⟨hp_fl, hp_pr⟩ ↦ ⟨?_, hp_pr⟩, fun ⟨hpq, hp_pr⟩ ↦ ⟨?_, hp_pr⟩⟩
    · have hpx : (p : ℝ) ≤ x := (Nat.cast_le.mpr hp_fl).trans (Nat.floor_le (by linarith))
      by_contra hnot
      have hnp := Nat.nextPrime_le_of_prime_gt (n := q) hp_pr (by omega)
      have : (Nat.nextPrime q : ℝ) ≤ x := (Nat.cast_le.mpr hnp).trans hpx
      linarith
    · exact Nat.le_floor ((Nat.cast_le.mpr hpq).trans hq_lt_x.le)
  have hψq := (abs_le.mp (abs_psi_sub_id_le_psiErrRH hRH (by linarith : (100 : ℝ) ≤ (q : ℝ)))).2
  have hψx := (abs_le.mp (abs_psi_sub_id_le_psiErrRH hRH (by linarith : (100 : ℝ) ≤ x))).1
  have hdiff_ψθ := PaperLib.LSeries.psi_sub_theta_le (x := x) (by linarith)
  have hθq_le := PaperLib.LSeries.theta_le_psi (q : ℝ)
  -- Upper bound `psiErrRH x` using `x ≤ (126/100) * q`:
  have h126_pow : (126 / 100 : ℝ) ^ ((3 : ℝ) / 2) ≤ (142 / 100 : ℝ) := by
    have hsqrt : Real.sqrt (126 / 100 : ℝ) ≤ (1125 / 1000 : ℝ) := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    nlinarith
  have hE1_x : psi1ErrRH x ≤ (142 / 100 : ℝ) * psi1ErrRH (q : ℝ) := by
    have hle1 : psi1ErrRH x ≤ psi1ErrRH ((126 / 100 : ℝ) * (q : ℝ)) :=
      psi1ErrRH_mono (by linarith) hx_le
    have hmul : ((126 / 100 : ℝ) * (q : ℝ)) ^ ((3 : ℝ) / 2) =
        (126 / 100 : ℝ) ^ ((3 : ℝ) / 2) * (q : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.mul_rpow (by norm_num) hq_pos.le
    unfold psi1ErrRH at hle1 ⊢
    rw [hmul] at hle1
    have hq32_nn : 0 ≤ (q : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hq_pos.le _
    nlinarith
  have hsqrt_x : Real.sqrt x ≤ (1125 / 1000 : ℝ) * Real.sqrt (q : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hx_le
    rw [Real.sqrt_mul (by norm_num)] at h1
    have hs : Real.sqrt (126 / 100 : ℝ) ≤ (1125 / 1000 : ℝ) := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    nlinarith [Real.sqrt_nonneg (q : ℝ)]
  have hpsiErr_x : psiErrRH x ≤ (120 / 100 : ℝ) * psiErrRH (q : ℝ) := by
    have hsqE : Real.sqrt (psi1ErrRH x) ≤ (120 / 100 : ℝ) * Real.sqrt (psi1ErrRH (q : ℝ)) := by
      have h1 := Real.sqrt_le_sqrt hE1_x
      have hs142 : Real.sqrt (142 / 100 : ℝ) ≤ (120 / 100 : ℝ) := by
        rw [Real.sqrt_le_iff]; constructor <;> norm_num
      rw [Real.sqrt_mul (by norm_num)] at h1
      nlinarith [Real.sqrt_nonneg (psi1ErrRH (q : ℝ))]
    unfold psiErrRH
    nlinarith [Real.sqrt_nonneg (q : ℝ)]
  have hlog4_6 : Real.log 4 + 6 < (74 / 10 : ℝ) := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have h_chain : x - (q : ℝ) ≤
      psiErrRH x + psiErrRH (q : ℝ) + (Real.log 4 + 6) * Real.sqrt x := by
    linarith
  have hcont : psiErrRH x + psiErrRH (q : ℝ) + (Real.log 4 + 6) * Real.sqrt x <
      (23 / 10 : ℝ) * psiErrRH (q : ℝ) + 10 * Real.sqrt (q : ℝ) := by
    nlinarith [Real.sqrt_nonneg x]
  dsimp [x] at h_chain
  linarith

/-! ### 3. Concavity Sharp $\frac{1}{2}$ Bound and Abel Representation of $H_\psi(q)$ -/

/-- Weight function `w(t) = (log t + 1) / (t² (log t)²) = -d/dt [(t log t)⁻¹]`. -/
@[expose] noncomputable def mertensWeight (t : ℝ) : ℝ :=
  (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)

private lemma hasDerivAt_inv_mul_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ (u * Real.log u)⁻¹) (-mertensWeight t) t := by
  have ht0 : 0 < t := by linarith
  have hlt : 0 < Real.log t := Real.log_pos ht
  have hprod : HasDerivAt (fun u : ℝ ↦ u * Real.log u) (Real.log t + 1) t := by
    convert (hasDerivAt_id' t).mul (Real.hasDerivAt_log ht0.ne') using 1
    field_simp [ht0.ne']
  convert hprod.inv (mul_pos ht0 hlt).ne' using 1
  unfold mertensWeight
  field_simp [ht0.ne', hlt.ne']

theorem mertensWeight_pos {t : ℝ} (ht : 1 < t) :
    0 < mertensWeight t := by
  unfold mertensWeight
  have ht0 : 0 < t := by linarith
  have hlt : 0 < Real.log t := Real.log_pos ht
  positivity

theorem mertensWeight_antitone {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    mertensWeight b ≤ mertensWeight a := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hla : 0 < Real.log a := Real.log_pos ha
  have hlb : 0 < Real.log b := Real.log_pos (ha.trans_le hab)
  have hlog : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have hdecomp : ∀ t : ℝ, 1 < t →
      mertensWeight t = (t ^ 2 * Real.log t)⁻¹ + (t ^ 2 * (Real.log t) ^ 2)⁻¹ := by
    intro t ht
    unfold mertensWeight
    have ht0 : 0 < t := by linarith
    have hlt : 0 < Real.log t := Real.log_pos ht
    field_simp [ht0.ne', hlt.ne']
  rw [hdecomp a ha, hdecomp b (ha.trans_le hab)]
  refine add_le_add ?_ ?_
  · exact inv_anti₀ (by positivity) (mul_le_mul (pow_le_pow_left₀ ha0.le hab 2) hlog hla.le (by positivity))
  · exact inv_anti₀ (by positivity)
      (mul_le_mul (pow_le_pow_left₀ ha0.le hab 2) (pow_le_pow_left₀ hla.le hlog 2) (by positivity) (by positivity))

private lemma continuousOn_mertensWeight {a b : ℝ} (ha : 1 < a) (_hab : a ≤ b) :
    ContinuousOn mertensWeight (Set.Icc a b) := by
  intro t ht
  have ht1 : 1 < t := ha.trans_le ht.1
  have ht0 : 0 < t := by linarith
  have hlt : 0 < Real.log t := Real.log_pos ht1
  unfold mertensWeight
  exact ((Real.continuousAt_log ht0.ne').add continuousAt_const).div
    ((continuousAt_id.pow 2).mul ((Real.continuousAt_log ht0.ne').pow 2))
    (mul_ne_zero (pow_ne_zero 2 ht0.ne') (pow_ne_zero 2 hlt.ne')) |>.continuousWithinAt

private lemma hasDerivAt_mertensWeight {t : ℝ} (ht : 1 < t) :
    HasDerivAt mertensWeight
      (-((2 * (Real.log t) ^ 2 + 3 * Real.log t + 2) / (t ^ 3 * (Real.log t) ^ 3))) t := by
  have ht0 : 0 < t := by linarith
  have hlt : 0 < Real.log t := Real.log_pos ht
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
  have hnum : HasDerivAt (fun u ↦ Real.log u + 1) t⁻¹ t := hlog.add_const 1
  have hden : HasDerivAt (fun u ↦ u ^ 2 * (Real.log u) ^ 2)
      (2 * t * (Real.log t) ^ 2 + 2 * t * Real.log t) t := by
    have hsq1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    convert hsq1.mul (hlog.pow 2) using 1
    have ht_eq : t ^ 2 * (↑(2 : ℕ) * Real.log t ^ (2 - 1) * t⁻¹) = 2 * t * Real.log t := by
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      calc t ^ 2 * (2 * Real.log t * t⁻¹)
          = 2 * (t * t⁻¹) * (t * Real.log t) := by ring
        _ = 2 * t * Real.log t := by rw [mul_inv_cancel₀ ht0.ne', mul_one]; ring
    show 2 * t * Real.log t ^ 2 + 2 * t * Real.log t =
      2 * t * (Real.log t ^ 2) + t ^ 2 * (↑(2 : ℕ) * Real.log t ^ (2 - 1) * t⁻¹)
    rw [ht_eq]
  have hdiv := hnum.div hden (mul_ne_zero (pow_ne_zero 2 ht0.ne') (pow_ne_zero 2 hlt.ne'))
  unfold mertensWeight
  refine hdiv.congr_deriv ?_
  have h1 : t ^ 3 * (Real.log t) ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 ht0.ne') (pow_ne_zero 3 hlt.ne')
  have h2 : (t ^ 2 * (Real.log t) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 2 ht0.ne') (pow_ne_zero 2 hlt.ne'))
  have htin : t⁻¹ * (t ^ 2 * (Real.log t) ^ 2) = t * (Real.log t) ^ 2 := by
    calc t⁻¹ * (t ^ 2 * (Real.log t) ^ 2)
        = (t⁻¹ * t) * (t * (Real.log t) ^ 2) := by ring
      _ = t * (Real.log t) ^ 2 := by rw [inv_mul_cancel₀ ht0.ne', one_mul]
  rw [htin, ← neg_div, div_eq_div_iff h2 h1]
  ring

private lemma log_log_sub_eq_integral {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    Real.log (Real.log b) - Real.log (Real.log a) = ∫ t in a..b, (t * Real.log t)⁻¹ := by
  symm
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ ↦ Real.log (Real.log u)) (t * Real.log t)⁻¹ t := by
    intro t ht
    have ht1 : 1 < t := (lt_min ha hb).trans_le ht.1
    have ht0 : 0 < t := by linarith
    have hlt : 0 < Real.log t := Real.log_pos ht1
    refine ((Real.hasDerivAt_log ht0.ne').log hlt.ne').congr_deriv ?_
    rw [div_eq_mul_inv, mul_inv]
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t * Real.log t)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    have ht1 : 1 < t := (lt_min ha hb).trans_le ht.1
    have ht0 : 0 < t := by linarith
    exact ((continuousAt_id.mul (Real.continuousAt_log ht0.ne')).inv₀
      (mul_pos ht0 (Real.log_pos ht1)).ne').continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Sharp factor-$1/2$ concavity upper bound for `log (log ·)`:
for all `x > 1` and `u > 1`, writing `m = min x u`,
`0 ≤ (u - x) / (x * log x) - (log (log u) - log (log x)) ≤ (1 / 2) * (u - x)² * mertensWeight m`. -/
theorem concavity_error_le_half {x u : ℝ} (hx : 1 < x) (hu : 1 < u) :
    (u - x) / (x * Real.log x) - (Real.log (Real.log u) - Real.log (Real.log x)) ≤
      (1 / 2 : ℝ) * (u - x) ^ 2 * mertensWeight (min x u) := by
  have hint_g : ∀ a b : ℝ, 1 < a → a ≤ b →
      IntervalIntegrable (fun t : ℝ ↦ (t * Real.log t)⁻¹) volume a b := fun a b ha hab ↦ by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab] at ht
    have ht1 : 1 < t := ha.trans_le ht.1
    exact ((continuousAt_id.mul (Real.continuousAt_log (zero_lt_one.trans ht1).ne')).inv₀
      (mul_pos (zero_lt_one.trans ht1) (Real.log_pos ht1)).ne').continuousWithinAt
  have hinv_diff : ∀ a b : ℝ, 1 < a → a ≤ b →
      (a * Real.log a)⁻¹ - (b * Real.log b)⁻¹ ≤ (b - a) * mertensWeight a := by
    intro a b ha hab
    have hderiv : ∀ s ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ ↦ -(t * Real.log t)⁻¹) (mertensWeight s) s := by
      intro s hs
      rw [Set.uIcc_of_le hab] at hs
      have h := (hasDerivAt_inv_mul_log (ha.trans_le hs.1)).neg
      rw [neg_neg] at h
      exact h
    have hint_w : IntervalIntegrable mertensWeight volume a b :=
      (continuousOn_mertensWeight ha hab).intervalIntegrable_of_Icc hab
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_w
    have hmono : ∫ s in a..b, mertensWeight s ≤ ∫ _ in a..b, mertensWeight a :=
      intervalIntegral.integral_mono_on hab hint_w intervalIntegrable_const fun s hs ↦
        mertensWeight_antitone ha hs.1
    rw [hftc, intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  rcases le_or_gt x u with hxu | hux
  · rw [min_eq_left hxu, log_log_sub_eq_integral hx hu]
    have hconst : (u - x) / (x * Real.log x) = ∫ _ in x..u, (x * Real.log x)⁻¹ := by
      rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint_g x u hx hxu)]
    have hrhs_int : ∫ t in x..u, (t - x) * mertensWeight x =
        (1 / 2 : ℝ) * (u - x) ^ 2 * mertensWeight x := by
      have hlin : ∫ t in x..u, (t - x) = (u - x) ^ 2 / 2 := by
        have hd : ∀ t ∈ Set.uIcc x u, HasDerivAt (fun s : ℝ ↦ (s - x) ^ 2 / 2) (t - x) t := by
          intro t _
          have h := ((hasDerivAt_id' t).sub_const x).pow 2
          convert h.div_const 2 using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_id.sub continuous_const).intervalIntegrable x u)]
        ring
      rw [intervalIntegral.integral_mul_const, hlin]
      ring
    rw [← hrhs_int]
    refine intervalIntegral.integral_mono_on hxu
      (intervalIntegrable_const.sub (hint_g x u hx hxu))
      (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable x u)
      fun t ht ↦ hinv_diff x t hx ht.1
  · rw [min_eq_right hux.le, log_log_sub_eq_integral hx hu, intervalIntegral.integral_symm u x]
    have hconst : (u - x) / (x * Real.log x) = -∫ _ in u..x, (x * Real.log x)⁻¹ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hconst, sub_neg_eq_add, neg_add_eq_sub,
      ← intervalIntegral.integral_sub (hint_g u x hu hux.le) intervalIntegrable_const]
    have hrhs_int : ∫ t in u..x, (x - t) * mertensWeight u =
        (1 / 2 : ℝ) * (u - x) ^ 2 * mertensWeight u := by
      have hlin : ∫ t in u..x, (x - t) = (u - x) ^ 2 / 2 := by
        have hd : ∀ t ∈ Set.uIcc u x, HasDerivAt (fun s : ℝ ↦ -((x - s) ^ 2 / 2)) (x - t) t := by
          intro t _
          have h := ((hasDerivAt_id' t).const_sub x).pow 2
          convert (h.div_const 2).neg using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.sub continuous_id).intervalIntegrable u x)]
        ring
      rw [intervalIntegral.integral_mul_const, hlin]
      ring
    rw [← hrhs_int]
    refine intervalIntegral.integral_mono_on hux.le
      ((hint_g u x hu hux.le).sub intervalIntegrable_const)
      (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable u x)
      fun t ht ↦ ?_
    exact (hinv_diff t x (hu.trans_le ht.1) ht.2).trans
      (mul_le_mul_of_nonneg_left (mertensWeight_antitone hu ht.1) (sub_nonneg.mpr ht.2))

/-- The RH-conditional Mertens tail for Chebyshev's `ψ`:
`H_ψ(x) = ∫ t in Set.Ioi x, (ψ(t) - t) * mertensWeight t`. -/
noncomputable def mertensPsiTail (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi x, (Chebyshev.psi t - t) * mertensWeight t

/-- Explicit RH upper bound on `|mertensPsiTail q|` for `q ≥ 2` from 1-step IBP of `ψ₁`. -/
@[expose] noncomputable def mertensPsiTailUB (q : ℝ) : ℝ :=
  psi1ErrRH q * mertensWeight q +
    ((2 + 3 / Real.log q + 2 / (Real.log q) ^ 2) / Real.log q) *
      ((94 / 1000 : ℝ) / Real.sqrt q + (184 / 100 : ℝ) / q + 9 / q ^ 2)

private lemma integrableOn_psi_sub_id_mul_mertensWeight_Ioc (x y : ℝ) (hx : 2 ≤ x) (hxy : x ≤ y) :
    IntegrableOn (fun t : ℝ ↦ (Chebyshev.psi t - t) * mertensWeight t) (Set.Ioc x y) := by
  have hx1 : 1 < x := by linarith
  have hψ_int : IntegrableOn (fun t : ℝ ↦ Chebyshev.psi t - t) (Set.Ioc x y) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mp
      ((PaperLib.LSeries.intervalIntegrable_psi x y).sub (continuous_id.intervalIntegrable x y))
  have hw_bound : ∀ t ∈ Set.Ioc x y, ‖mertensWeight t‖ ≤ mertensWeight x := fun t ht ↦ by
    rw [Real.norm_of_nonneg (mertensWeight_pos (hx1.trans_le ht.1.le)).le]
    exact mertensWeight_antitone hx1 ht.1.le
  have hprod := hψ_int.bdd_mul (c := mertensWeight x)
    ((continuousOn_mertensWeight hx1 hxy).mono Set.Ioc_subset_Icc_self |>.aestronglyMeasurable
      measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc hw_bound)
  exact hprod.congr (ae_of_all _ fun _ ↦ mul_comm _ _)

private lemma integrableOn_mertensPsiTail_of_rh (hRH : RiemannHypothesis) {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn (fun t : ℝ ↦ (Chebyshev.psi t - t) * mertensWeight t) (Set.Ioi x) := by
  have hx100 : Set.Ioi x = Set.Ioc x (max x 100) ∪ Set.Ioi (max x 100) := by
    ext t
    simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Ioc, le_max_iff]
    rcases le_or_gt t (max x 100) with h | h
    · constructor
      · intro hxt; exact Or.inl ⟨hxt, le_max_iff.mp h⟩
      · rintro (⟨hxt, _⟩ | hgt)
        · exact hxt
        · linarith
    · constructor
      · intro _; exact Or.inr h
      · rintro (⟨hxt, _⟩ | _)
        · exact hxt
        · exact (le_max_left x 100).trans_lt h
  have hm_fun : AEStronglyMeasurable
      (fun t : ℝ ↦ (Chebyshev.psi t - t) * mertensWeight t)
      (volume.restrict (Set.Ioi x)) := by
    have hm1 : Measurable (fun t : ℝ ↦ Chebyshev.psi t - t) :=
      Chebyshev.psi_mono.measurable.sub measurable_id
    have hm2 : Measurable mertensWeight := by
      unfold mertensWeight
      exact ((Real.measurable_log.add measurable_const).div
        ((measurable_id.pow_const 2).mul (Real.measurable_log.pow_const 2)))
    exact (hm1.mul hm2).aestronglyMeasurable
  rw [hx100]
  refine IntegrableOn.union
    (integrableOn_psi_sub_id_mul_mertensWeight_Ioc x (max x 100) hx (le_max_left x 100)) ?_
  set M := max x 100
  have hM100 : 100 ≤ M := le_max_right x 100
  have hmaj : IntegrableOn (fun t : ℝ ↦ (4 : ℝ) * t ^ (-(5 / 4 : ℝ))) (Set.Ioi M) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith : (0 : ℝ) < M)).const_mul 4
  refine hmaj.mono' (hm_fun.mono_set (Set.Ioi_subset_Ioi (le_max_left x 100))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htM : M < t := ht
  have ht100 : 100 ≤ t := by linarith
  have ht_pos : 0 < t := by linarith
  have hψ_bd := abs_psi_sub_id_le_psiErrRH hRH ht100
  have hψ_pow := psiErrRH_le_two_rpow ht100
  have hlogt : 1 ≤ Real.log t := by
    have := Real.log_le_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9] : (Real.exp 1 : ℝ) ≤ t)
    rwa [Real.log_exp] at this
  have hw_bd : mertensWeight t ≤ 2 / t ^ 2 := by
    unfold mertensWeight
    have h1 : Real.log t + 1 ≤ 2 * (Real.log t) ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (mul_pos (pow_pos ht_pos 2) (pow_pos (by linarith : 0 < Real.log t) 2))
      (pow_pos ht_pos 2)]
    nlinarith [sq_pos_of_pos ht_pos, sq_pos_of_pos (by linarith : 0 < Real.log t)]
  have hnorm_eq : ‖(Chebyshev.psi t - t) * mertensWeight t‖ =
      |Chebyshev.psi t - t| * mertensWeight t := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mertensWeight_pos (by linarith))]
  rw [hnorm_eq]
  have hcomb : |Chebyshev.psi t - t| * mertensWeight t ≤ (2 * t ^ ((3 : ℝ) / 4)) * (2 / t ^ 2) :=
    mul_le_mul (hψ_bd.trans hψ_pow) hw_bd (mertensWeight_pos (by linarith)).le (by positivity)
  have hrpow_id : (2 * t ^ ((3 : ℝ) / 4)) * (2 / t ^ 2) = 4 * t ^ (-(5 / 4 : ℝ)) := by
    have h2inv : 2 / t ^ 2 = 2 * t ^ (-(2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast t 2, ← Real.rpow_neg ht_pos.le]
      norm_num
    rw [h2inv,
      show (2 * t ^ ((3 : ℝ) / 4)) * (2 * t ^ (-(2 : ℝ))) =
        4 * (t ^ ((3 : ℝ) / 4) * t ^ (-(2 : ℝ))) by ring,
      ← Real.rpow_add ht_pos]
    norm_num
  rw [hrpow_id] at hcomb
  exact hcomb.trans (by linarith [Real.rpow_nonneg ht_pos.le (-(5 / 4 : ℝ))])

/-- Exact Stieltjes–Abel formula relating `∑ Λ(n)/(n log n) - log log x - γ` to `mertensPsiTail x`. -/
theorem sum_vonMangoldt_sub_log_log_sub_gamma_eq (hRH : RiemannHypothesis)
    {x : ℝ} (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log n) -
        Real.log (Real.log x) - Real.eulerMascheroniConstant =
      (Chebyshev.psi x - x) / (x * Real.log x) - mertensPsiTail x := by
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  let c : ℕ → ℝ := fun k ↦ ArithmeticFunction.vonMangoldt k
  let f : ℝ → ℝ := fun t ↦ (t * Real.log t)⁻¹
  have hc_sum : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = Chebyshev.psi t := fun t ↦ by
    simpa [c] using (Chebyshev.psi_eq_sum_Icc t).symm
  have hident : ∀ y : ℝ, x ≤ y →
      (∑ n ∈ Finset.Icc 2 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log n) -
          Real.log (Real.log y)) -
        (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log n) -
          Real.log (Real.log x)) =
      (Chebyshev.psi y - y) / (y * Real.log y) - (Chebyshev.psi x - x) / (x * Real.log x) +
        ∫ t in x..y, (Chebyshev.psi t - t) * mertensWeight t := by
    intro y hxy
    have hy1 : 1 < y := hx1.trans_le hxy
    have hy0 : 0 < y := by linarith
    have hf_deriv : ∀ t ∈ Set.Icc x y, HasDerivAt f (-mertensWeight t) t :=
      fun t ht ↦ hasDerivAt_inv_mul_log (hx1.trans_le ht.1)
    have hcont_w : ContinuousOn mertensWeight (Set.Icc x y) := continuousOn_mertensWeight hx1 hxy
    have hdf_int : IntegrableOn (deriv f) (Set.Icc x y) :=
      hcont_w.neg.integrableOn_Icc.congr_fun
        (fun t ht ↦ ((hf_deriv t ht).deriv).symm) measurableSet_Icc
    have habel := sum_mul_eq_sub_sub_integral_mul c hx0.le hxy
      (fun t ht ↦ (hf_deriv t ht).differentiableAt) hdf_int
    have hsum_diff : ∑ n ∈ Finset.Icc 2 ⌊y⌋₊, Λ n / ((n : ℝ) * Real.log n) -
          ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, Λ n / ((n : ℝ) * Real.log n) =
        ∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, f k * c k := by
      have hsub : Finset.Icc 2 ⌊x⌋₊ ⊆ Finset.Icc 2 ⌊y⌋₊ :=
        Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)
      rw [← Finset.sum_sdiff_eq_sub hsub]
      have hx2_fl : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
      have hsdiff : Finset.Icc 2 ⌊y⌋₊ \ Finset.Icc 2 ⌊x⌋₊ = Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ := by
        ext k
        simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
        omega
      rw [hsdiff]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [f, c]
      ring
    have hint_psi : ∫ t in Set.Ioc x y, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
        -(∫ t in x..y, Chebyshev.psi t * mertensWeight t) := by
      rw [intervalIntegral.integral_of_le hxy, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [(hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv, hc_sum]
      ring
    have hloglog : Real.log (Real.log y) - Real.log (Real.log x) =
        (1 / Real.log y - 1 / Real.log x) +
          ∫ t in x..y, t * mertensWeight t := by
      have hderiv_g : ∀ t ∈ Set.uIcc x y,
          HasDerivAt (fun u : ℝ ↦ Real.log (Real.log u) - 1 / Real.log u)
            (t * mertensWeight t) t := by
        intro t ht
        rw [Set.uIcc_of_le hxy] at ht
        have ht1 : 1 < t := hx1.trans_le ht.1
        have ht0 : 0 < t := by linarith
        have hlt : 0 < Real.log t := Real.log_pos ht1
        have h1 : HasDerivAt (fun u : ℝ ↦ Real.log (Real.log u)) (t⁻¹ / Real.log t) t :=
          (Real.hasDerivAt_log ht0.ne').log hlt.ne'
        have h2 : HasDerivAt (fun u : ℝ ↦ 1 / Real.log u) (-(1 / (t * (Real.log t) ^ 2))) t := by
          have hinv := (Real.hasDerivAt_log ht0.ne').inv hlt.ne'
          refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ one_div _)).congr_deriv ?_
          field_simp [ht0.ne', hlt.ne']
        convert h1.sub h2 using 1
        unfold mertensWeight
        field_simp [ht0.ne', hlt.ne']
        ring
      have hint_tw : IntervalIntegrable (fun t : ℝ ↦ t * mertensWeight t) volume x y :=
        ((continuousOn_id : ContinuousOn (fun t : ℝ ↦ t) (Set.Icc x y)).mul hcont_w).intervalIntegrable_of_Icc hxy
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_g hint_tw
      linarith
    have hint_sub : ∫ t in x..y, (Chebyshev.psi t - t) * mertensWeight t =
        (∫ t in x..y, Chebyshev.psi t * mertensWeight t) - (∫ t in x..y, t * mertensWeight t) := by
      have hψ_ioc : IntegrableOn Chebyshev.psi (Set.Ioc x y) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mp
          (PaperLib.LSeries.intervalIntegrable_psi x y)
      have hprod_ioc : IntegrableOn (fun t : ℝ ↦ Chebyshev.psi t * mertensWeight t) (Set.Ioc x y) :=
        (hψ_ioc.bdd_mul (c := mertensWeight x)
          ((hcont_w.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
            rw [Real.norm_of_nonneg (mertensWeight_pos (hx1.trans_le ht.1.le)).le]
            exact mertensWeight_antitone hx1 ht.1.le)).congr
          (ae_of_all _ fun _ ↦ mul_comm _ _)
      have h1 : IntervalIntegrable (fun t : ℝ ↦ Chebyshev.psi t * mertensWeight t) volume x y :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr hprod_ioc
      have h2 : IntervalIntegrable (fun t : ℝ ↦ t * mertensWeight t) volume x y :=
        ((continuousOn_id : ContinuousOn (fun t : ℝ ↦ t) (Set.Icc x y)).mul hcont_w).intervalIntegrable_of_Icc hxy
      simpa [sub_mul] using intervalIntegral.integral_sub h1 h2
    have hsum_step :
        ∑ n ∈ Finset.Icc 2 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log n) -
          ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log n) =
        Chebyshev.psi y / (y * Real.log y) - Chebyshev.psi x / (x * Real.log x) +
          ∫ t in x..y, Chebyshev.psi t * mertensWeight t := by
      have hf_y : f y * Chebyshev.psi y = Chebyshev.psi y / (y * Real.log y) := by
        simp [f, div_eq_mul_inv, mul_comm]
      have hf_x : f x * Chebyshev.psi x = Chebyshev.psi x / (x * Real.log x) := by
        simp [f, div_eq_mul_inv, mul_comm]
      rw [hsum_diff, habel, hc_sum y, hc_sum x, hint_psi]
      linarith
    have hdiv_y : y / (y * Real.log y) = 1 / Real.log y := by
      have h0 : y ≠ 0 := hy0.ne'; field_simp
    have hdiv_x : x / (x * Real.log x) = 1 / Real.log x := by
      have h0 : x ≠ 0 := hx0.ne'; field_simp
    have hsplit_y : (Chebyshev.psi y - y) / (y * Real.log y) =
        Chebyshev.psi y / (y * Real.log y) - 1 / Real.log y := by
      rw [sub_div, hdiv_y]
    have hsplit_x : (Chebyshev.psi x - x) / (x * Real.log x) =
        Chebyshev.psi x / (x * Real.log x) - 1 / Real.log x := by
      rw [sub_div, hdiv_x]
    linarith
  have hint2 := integrableOn_mertensPsiTail_of_rh hRH hx
  have hlim_tail : Tendsto (fun y : ℝ ↦ ∫ t in x..y, (Chebyshev.psi t - t) * mertensWeight t)
      atTop (𝓝 (mertensPsiTail x)) :=
    intervalIntegral_tendsto_integral_Ioi x hint2 tendsto_id
  have hlim_err : Tendsto (fun y : ℝ ↦ (Chebyshev.psi y - y) / (y * Real.log y)) atTop (𝓝 0) := by
    have hzero : Tendsto (fun y : ℝ ↦ psiErrRH y / (y * Real.log y)) atTop (𝓝 0) := by
      have hle : ∀ᶠ y : ℝ in atTop, ‖psiErrRH y / (y * Real.log y)‖ ≤ 2 * y ^ (-(1 / 4 : ℝ)) := by
        filter_upwards [eventually_ge_atTop (100 : ℝ)] with y hy
        have hy_pos : 0 < y := by linarith
        have hψ_pow := psiErrRH_le_two_rpow hy
        have hlogy : 1 ≤ Real.log y := by
          have := Real.log_le_log (Real.exp_pos 1)
            (by linarith [Real.exp_one_lt_d9] : (Real.exp 1 : ℝ) ≤ y)
          rwa [Real.log_exp] at this
        rw [Real.norm_of_nonneg (div_nonneg (psiErrRH_pos hy_pos.le).le (mul_nonneg hy_pos.le (by linarith)))]
        have hden : y ≤ y * Real.log y := le_mul_of_one_le_right hy_pos.le hlogy
        calc psiErrRH y / (y * Real.log y)
            ≤ (2 * y ^ ((3 : ℝ) / 4)) / y := div_le_div₀ (by positivity) hψ_pow hy_pos hden
          _ = 2 * y ^ (-(1 / 4 : ℝ)) := by
              rw [mul_div_assoc, div_eq_mul_inv, show y⁻¹ = y ^ (-(1 : ℝ)) from (Real.rpow_neg_one y).symm,
                ← Real.rpow_add hy_pos]
              norm_num
      have htend_rpow : Tendsto (fun y : ℝ ↦ 2 * y ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 2
      exact squeeze_zero_norm' hle htend_rpow
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_ge_atTop (100 : ℝ)] with y hy
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos (by linarith) (Real.log_pos (by linarith)))]
    exact div_le_div_of_nonneg_right (abs_psi_sub_id_le_psiErrRH hRH hy)
      (mul_nonneg (by linarith) (Real.log_pos (by linarith)).le)
  have hlim_lhs : Tendsto (fun y : ℝ ↦
      ∑ n ∈ Finset.Icc 2 ⌊y⌋₊, Λ n / ((n : ℝ) * Real.log n) - Real.log (Real.log y))
      atTop (𝓝 Real.eulerMascheroniConstant) :=
    TauCeti.tendsto_sum_Icc_vonMangoldt_div_mul_log_sub_log_log
  have hlim_rhs : Tendsto (fun y : ℝ ↦
      (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, Λ n / ((n : ℝ) * Real.log n) - Real.log (Real.log x)) +
        ((Chebyshev.psi y - y) / (y * Real.log y) - (Chebyshev.psi x - x) / (x * Real.log x) +
          ∫ t in x..y, (Chebyshev.psi t - t) * mertensWeight t))
      atTop (𝓝 ((∑ n ∈ Finset.Icc 2 ⌊x⌋₊, Λ n / ((n : ℝ) * Real.log n) - Real.log (Real.log x)) +
        (0 - (Chebyshev.psi x - x) / (x * Real.log x) + mertensPsiTail x))) :=
    tendsto_const_nhds.add ((hlim_err.sub tendsto_const_nhds).add hlim_tail)
  have heq_ev : (fun y : ℝ ↦
      ∑ n ∈ Finset.Icc 2 ⌊y⌋₊, Λ n / ((n : ℝ) * Real.log n) - Real.log (Real.log y)) =ᶠ[atTop]
      fun y : ℝ ↦
        (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, Λ n / ((n : ℝ) * Real.log n) - Real.log (Real.log x)) +
          ((Chebyshev.psi y - y) / (y * Real.log y) - (Chebyshev.psi x - x) / (x * Real.log x) +
            ∫ t in x..y, (Chebyshev.psi t - t) * mertensWeight t) := by
    filter_upwards [eventually_ge_atTop x] with y hxy
    linarith [hident y hxy]
  have heq_lim := tendsto_nhds_unique (hlim_lhs.congr' heq_ev) hlim_rhs
  linarith

/-- Finite 1-step IBP formula for `∫ t in x..y, (ψ t - t) * mertensWeight t` via Fubini. -/
private lemma intervalIntegral_psi_sub_id_mul_mertensWeight_eq {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    ∫ t in x..y, (Chebyshev.psi t - t) * mertensWeight t =
      ((∫ s in (0 : ℝ)..y, Chebyshev.psi s) - y ^ 2 / 2) * mertensWeight y -
        ((∫ s in (0 : ℝ)..x, Chebyshev.psi s) - x ^ 2 / 2) * mertensWeight x +
        ∫ t in x..y, ((∫ s in (0 : ℝ)..t, Chebyshev.psi s) - t ^ 2 / 2) *
          ((2 * (Real.log t) ^ 2 + 3 * Real.log t + 2) / (t ^ 3 * (Real.log t) ^ 3)) := by
  have hx1 : 1 < x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hx0 : 0 ≤ x := by linarith
  let w := mertensWeight
  let wd : ℝ → ℝ := fun t ↦ (2 * (Real.log t) ^ 2 + 3 * Real.log t + 2) / (t ^ 3 * (Real.log t) ^ 3)
  let g : ℝ → ℝ := fun s ↦ Chebyshev.psi s - s
  let G : ℝ → ℝ := fun t ↦ (∫ s in (0 : ℝ)..t, Chebyshev.psi s) - t ^ 2 / 2
  have hG_eq : ∀ t : ℝ, 0 ≤ t → G t = ∫ s in Set.Ioc 0 t, g s := fun t ht ↦ by
    have hsq : ∫ s in (0 : ℝ)..t, s = t ^ 2 / 2 := by
      have := _root_.integral_id (a := (0 : ℝ)) (b := t)
      simp [this]
    dsimp [G, g]
    have hid_int : IntervalIntegrable (fun s : ℝ ↦ s) volume 0 t :=
      continuous_id.intervalIntegrable 0 t
    rw [← hsq, ← intervalIntegral.integral_sub (PaperLib.LSeries.intervalIntegrable_psi 0 t) hid_int,
      intervalIntegral.integral_of_le ht]
  have hwd_cont : ContinuousOn wd (Set.Icc x y) := by
    intro t ht
    have ht1 : 1 < t := hx1.trans_le ht.1
    have ht0 : 0 < t := by linarith
    have hlt : 0 < Real.log t := Real.log_pos ht1
    exact (((((Real.continuousAt_log ht0.ne').pow 2).const_mul 2).add
      ((Real.continuousAt_log ht0.ne').const_mul 3)).add continuousAt_const).div
      ((continuousAt_id.pow 3).mul ((Real.continuousAt_log ht0.ne').pow 3))
      (mul_ne_zero (pow_ne_zero 3 ht0.ne') (pow_ne_zero 3 hlt.ne')) |>.continuousWithinAt
  have hg_int : IntegrableOn g (Set.Ioc 0 y) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy0).mp
      ((PaperLib.LSeries.intervalIntegrable_psi 0 y).sub (continuous_id.intervalIntegrable 0 y))
  have hwd_int : IntegrableOn wd (Set.Ioc x y) :=
    hwd_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ g p.1 * wd p.2)
      ((volume.restrict (Set.Ioc 0 y)).prod (volume.restrict (Set.Ioc x y))) :=
    hg_int.mul_prod hwd_int
  have htri_int : Integrable (Function.uncurry fun s t : ℝ ↦ if s < t then g s * wd t else 0)
      ((volume.restrict (Set.Ioc 0 y)).prod (volume.restrict (Set.Ioc x y))) := by
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
    exact (hprod_int.indicator hmeas).congr
      (Eventually.of_forall fun p ↦ by simp [Function.uncurry, Set.indicator])
  have hswap := MeasureTheory.integral_integral_swap htri_int
  -- Evaluate inner integral on LHS (`p.1` first for fixed `t = p.2 ∈ Ioc x y`):
  have hlhs_eq : ∫ t in Set.Ioc x y, (∫ s in Set.Ioc 0 y, if s < t then g s * wd t else 0) =
      ∫ t in x..y, G t * wd t := by
    rw [intervalIntegral.integral_of_le hxy]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have heq_sub : ∫ s in Set.Ioc 0 y, (if s < t then g s * wd t else 0) =
        ∫ s in Set.Ioc 0 t, g s * wd t := by
      have hsub : Set.Ioo 0 t ⊆ Set.Ioc 0 y := Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right ht.2)
      have hcongr : Set.EqOn (fun s ↦ if s < t then g s * wd t else 0)
          (Set.indicator (Set.Ioo 0 t) (fun s ↦ g s * wd t)) (Set.Ioc 0 y) := by
        intro s hs
        by_cases hst : s < t
        · have : s ∈ Set.Ioo (0 : ℝ) t := ⟨hs.1, hst⟩
          simp [this, hst]
        · have : s ∉ Set.Ioo (0 : ℝ) t := fun h ↦ hst h.2
          simp [this, hst]
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
        setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [heq_sub, integral_mul_const, hG_eq t ht0]
  -- Evaluate inner integral on RHS (`t = p.2` first for fixed `s = p.1 ∈ Ioc 0 y`):
  have hrhs_eq : ∫ s in Set.Ioc 0 y, (∫ t in Set.Ioc x y, if s < t then g s * wd t else 0) =
      (∫ t in x..y, g t * w t) + G x * w x - G y * w y := by
    have hftc_wd : ∀ a b : ℝ, x ≤ a → a ≤ b → b ≤ y →
        ∫ t in Set.Ioc a b, wd t = w a - w b := by
      intro a b hxa hab hby
      have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt w (-wd t) t := by
        intro t ht
        rw [Set.uIcc_of_le hab] at ht
        exact hasDerivAt_mertensWeight (hx1.trans_le (hxa.trans ht.1))
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hwd_cont.mono (Set.Icc_subset_Icc hxa hby)).neg.intervalIntegrable_of_Icc hab)
      rw [intervalIntegral.integral_neg] at hint
      rw [← intervalIntegral.integral_of_le hab]
      linarith
    have hinner : Set.EqOn
        (fun s : ℝ ↦ ∫ t in Set.Ioc x y, if s < t then g s * wd t else 0)
        (fun s : ℝ ↦ if s ≤ x then g s * (w x - w y) else g s * (w s - w y))
        (Set.Ioc 0 y) := by
      intro s hs
      by_cases hsx : s ≤ x
      · simp only [hsx, ite_true]
        have hcongr : Set.EqOn (fun t ↦ if s < t then g s * wd t else 0) (fun t ↦ g s * wd t) (Set.Ioc x y) :=
          fun t ht ↦ by simp [hsx.trans_lt ht.1]
        rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul,
          hftc_wd x y le_rfl hxy le_rfl]
      · simp only [hsx, ite_false]
        have hxs : x < s := lt_of_not_ge hsx
        have hsub : Set.Ioc s y ⊆ Set.Ioc x y := Set.Ioc_subset_Ioc_left hxs.le
        have hcongr : Set.EqOn (fun t ↦ if s < t then g s * wd t else 0)
            (Set.indicator (Set.Ioc s y) (fun t ↦ g s * wd t)) (Set.Ioc x y) := by
          intro t ht
          by_cases hst : s < t
          · have : t ∈ Set.Ioc s y := ⟨hst, ht.2⟩
            simp [this, hst]
          · have : t ∉ Set.Ioc s y := fun h ↦ hst h.1
            simp [this, hst]
        have heq_s : ∫ t in Set.Ioc x y, (if s < t then g s * wd t else 0) =
            ∫ t in Set.Ioc s y, g s * wd t := by
          rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
            setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
        rw [heq_s, integral_const_mul, hftc_wd s y hxs.le hs.2 le_rfl]
    rw [setIntegral_congr_fun measurableSet_Ioc hinner]
    have hIoc_split : Set.Ioc 0 y = Set.Ioc 0 x ∪ Set.Ioc x y := (Set.Ioc_union_Ioc_eq_Ioc hx0 hxy).symm
    have hdisj : Disjoint (Set.Ioc 0 x) (Set.Ioc x y) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
    have hleft_int : IntegrableOn (fun s ↦ if s ≤ x then g s * (w x - w y) else g s * (w s - w y))
        (Set.Ioc 0 x) := by
      have hg_x : IntegrableOn g (Set.Ioc 0 x) := hg_int.mono_set (Set.Ioc_subset_Ioc_right hxy)
      exact (hg_x.mul_const (w x - w y)).congr
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by simp [hs.2])
    have hright_int : IntegrableOn (fun s ↦ if s ≤ x then g s * (w x - w y) else g s * (w s - w y))
        (Set.Ioc x y) := by
      have hg_xy : IntegrableOn g (Set.Ioc x y) := hg_int.mono_set (Set.Ioc_subset_Ioc_left hx0)
      have hgw : IntegrableOn (fun s ↦ g s * w s) (Set.Ioc x y) := by
        have hψw := integrableOn_psi_sub_id_mul_mertensWeight_Ioc x y hx hxy
        exact hψw
      exact (hgw.sub (hg_xy.mul_const (w y))).congr
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
          have : ¬ s ≤ x := not_le.mpr hs.1
          simp [this, mul_sub])
    rw [hIoc_split, setIntegral_union hdisj measurableSet_Ioc hleft_int hright_int]
    have hint1 : ∫ s in Set.Ioc 0 x, (if s ≤ x then g s * (w x - w y) else g s * (w s - w y)) =
        G x * (w x - w y) := by
      rw [setIntegral_congr_fun measurableSet_Ioc
          (show Set.EqOn (fun s ↦ if s ≤ x then g s * (w x - w y) else g s * (w s - w y))
              (fun s ↦ g s * (w x - w y)) (Set.Ioc 0 x) from fun s hs ↦ by
                simp only [hs.2, ↓reduceIte]),
        integral_mul_const, hG_eq x hx0]
    have hint2 : ∫ s in Set.Ioc x y, (if s ≤ x then g s * (w x - w y) else g s * (w s - w y)) =
        (∫ t in x..y, g t * w t) - (G y - G x) * w y := by
      have hg_xy : IntegrableOn g (Set.Ioc x y) := hg_int.mono_set (Set.Ioc_subset_Ioc_left hx0)
      have hgw := integrableOn_psi_sub_id_mul_mertensWeight_Ioc x y hx hxy
      rw [setIntegral_congr_fun measurableSet_Ioc
          (show Set.EqOn (fun s ↦ if s ≤ x then g s * (w x - w y) else g s * (w s - w y))
              (fun s ↦ g s * w s - g s * w y) (Set.Ioc x y) from fun s hs ↦ by
                dsimp only; simp only [not_le.mpr hs.1, ↓reduceIte, mul_sub]),
        integral_sub hgw (hg_xy.mul_const (w y)), intervalIntegral.integral_of_le hxy,
        integral_mul_const]
      have hGyx : ∫ s in Set.Ioc x y, g s = G y - G x := by
        rw [hG_eq y hy0, hG_eq x hx0]
        have hdisj' : Disjoint (Set.Ioc 0 x) (Set.Ioc x y) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
        have h1 : IntegrableOn g (Set.Ioc 0 x) := hg_int.mono_set (Set.Ioc_subset_Ioc_right hxy)
        have h2 : IntegrableOn g (Set.Ioc x y) := hg_xy
        have hu := setIntegral_union hdisj' measurableSet_Ioc h1 h2
        rw [Set.Ioc_union_Ioc_eq_Ioc hx0 hxy] at hu
        linarith
      rw [hGyx]
    rw [hint1, hint2]
    ring
  rw [hlhs_eq, hrhs_eq] at hswap
  dsimp only [G, w] at hswap
  linarith

/-- Explicit RH upper bound `|mertensPsiTail q| ≤ mertensPsiTailUB q` for all `q ≥ 2`. -/
theorem abs_mertensPsiTail_le_of_rh (hRH : RiemannHypothesis) {q : ℝ} (hq : 2 ≤ q) :
    |mertensPsiTail q| ≤ mertensPsiTailUB q := by
  have hq1 : 1 < q := by linarith
  have hq_pos : 0 < q := by linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq1
  let wd : ℝ → ℝ := fun t ↦ (2 * (Real.log t) ^ 2 + 3 * Real.log t + 2) / (t ^ 3 * (Real.log t) ^ 3)
  let K : ℝ := 2 + 3 / Real.log q + 2 / (Real.log q) ^ 2
  have hK_nn : 0 ≤ K := by positivity
  have hwd_le : ∀ t : ℝ, q ≤ t → 0 ≤ wd t ∧
      wd t ≤ (K / Real.log q) / t ^ 3 := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have hlt_ge : Real.log q ≤ Real.log t := Real.log_le_log hq_pos ht
    have hlt_pos : 0 < Real.log t := by linarith
    refine ⟨by dsimp [wd]; positivity, ?_⟩
    have hnum_eq : wd t = ((2 + 3 / Real.log t + 2 / (Real.log t) ^ 2) / Real.log t) / t ^ 3 := by
      dsimp [wd]
      field_simp [ht_pos.ne', hlt_pos.ne']
    rw [hnum_eq]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg ht_pos.le 3)
    have hnum_le : 2 + 3 / Real.log t + 2 / (Real.log t) ^ 2 ≤ K := by
      dsimp [K]
      gcongr
    exact div_le_div₀ (by positivity) hnum_le hlogq_pos hlt_ge
  have hbound_y : ∀ y : ℝ, q ≤ y →
      |∫ t in q..y, (Chebyshev.psi t - t) * mertensWeight t| ≤
        |(∫ s in (0 : ℝ)..y, Chebyshev.psi s) - y ^ 2 / 2| * mertensWeight y +
          mertensPsiTailUB q := by
    intro y hqy
    rw [intervalIntegral_psi_sub_id_mul_mertensWeight_eq hq hqy]
    have h_abs1 : |(∫ s in (0 : ℝ)..q, Chebyshev.psi s) - q ^ 2 / 2| *
        mertensWeight q ≤ psi1ErrRH q * mertensWeight q :=
      mul_le_mul_of_nonneg_right (abs_psi1_sub_half_sq_le_psi1ErrRH hRH hq)
        (mertensWeight_pos hq1).le
    let maj : ℝ → ℝ := fun t ↦ (K / Real.log q) *
      ((47 / 1000 : ℝ) * t ^ (-(3 / 2 : ℝ)) + (184 / 100 : ℝ) * t ^ (-(2 : ℝ)) + 18 * t ^ (-(3 : ℝ)))
    have hmaj_cont : ContinuousOn maj (Set.Icc q y) := by
      refine ContinuousOn.const_mul ?_ _
      refine (((continuousOn_id.rpow continuousOn_const fun t ht ↦
          Or.inl (by linarith [ht.1] : (0 : ℝ) < t).ne').const_mul _).add
        ((continuousOn_id.rpow continuousOn_const fun t ht ↦
          Or.inl (by linarith [ht.1] : (0 : ℝ) < t).ne').const_mul _)).add
        ((continuousOn_id.rpow continuousOn_const fun t ht ↦
          Or.inl (by linarith [ht.1] : (0 : ℝ) < t).ne').const_mul _)
    have hE1_cont : ContinuousOn (fun t : ℝ ↦
        ((∫ s in (0 : ℝ)..t, Chebyshev.psi s) - t ^ 2 / 2) * wd t) (Set.Icc q y) := by
      have hpsi1_cont : Continuous (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, Chebyshev.psi s) - t ^ 2 / 2) :=
        PaperLib.LSeries.continuous_psi1.sub ((continuous_id.pow 2).div_const 2)
      refine hpsi1_cont.continuousOn.mul fun t ht ↦ ?_
      have ht1 : 1 < t := hq1.trans_le ht.1
      have ht0 : 0 < t := by linarith
      have hlt : 0 < Real.log t := Real.log_pos ht1
      exact (((((Real.continuousAt_log ht0.ne').pow 2).const_mul 2).add
        ((Real.continuousAt_log ht0.ne').const_mul 3)).add continuousAt_const).div
        ((continuousAt_id.pow 3).mul ((Real.continuousAt_log ht0.ne').pow 3))
        (mul_ne_zero (pow_ne_zero 3 ht0.ne') (pow_ne_zero 3 hlt.ne')) |>.continuousWithinAt
    have h_abs_int : |∫ t in q..y, ((∫ s in (0 : ℝ)..t, Chebyshev.psi s) - t ^ 2 / 2) * wd t| ≤
        ∫ t in q..y, maj t := by
      refine (intervalIntegral.abs_integral_le_integral_abs hqy).trans ?_
      have hE1_abs_int : IntervalIntegrable (fun t : ℝ ↦
          |((∫ s in (0 : ℝ)..t, Chebyshev.psi s) - t ^ 2 / 2) * wd t|) volume q y :=
        (hE1_cont.abs).intervalIntegrable_of_Icc hqy
      have hmaj_int : IntervalIntegrable maj volume q y :=
        hmaj_cont.intervalIntegrable_of_Icc hqy
      refine intervalIntegral.integral_mono_on hqy hE1_abs_int hmaj_int fun t ht ↦ ?_
      have ht2 : 2 ≤ t := hq.trans ht.1
      have ht_pos : 0 < t := by linarith
      obtain ⟨hwd_nn, hwd_ub⟩ := hwd_le t ht.1
      rw [abs_mul, abs_of_nonneg hwd_nn]
      have hE1_t := abs_psi1_sub_half_sq_le_psi1ErrRH hRH ht2
      have hprod : psi1ErrRH t * wd t ≤ psi1ErrRH t * ((K / Real.log q) / t ^ 3) :=
        mul_le_mul_of_nonneg_left hwd_ub (psi1ErrRH_pos ht_pos.le).le
      have hsim : psi1ErrRH t * ((K / Real.log q) / t ^ 3) = maj t := by
        unfold psi1ErrRH
        dsimp [maj]
        have h1 : t ^ ((3 : ℝ) / 2) / t ^ 3 = t ^ (-(3 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_natCast t 3, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
          norm_num
        have h2 : t / t ^ 3 = t ^ (-(2 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_natCast t 3, ← Real.rpow_neg ht_pos.le]
          nth_rw 1 [← Real.rpow_one t]
          rw [← Real.rpow_add ht_pos]
          norm_num
        have h3 : (1 : ℝ) / t ^ 3 = t ^ (-(3 : ℝ)) := by
          rw [one_div, ← Real.rpow_natCast t 3, ← Real.rpow_neg ht_pos.le]; norm_num
        calc ((47 / 1000 : ℝ) * t ^ ((3 : ℝ) / 2) + (184 / 100 : ℝ) * t + 18) * ((K / Real.log q) / t ^ 3)
            = (K / Real.log q) * ((47 / 1000 : ℝ) * (t ^ ((3 : ℝ) / 2) / t ^ 3) +
                (184 / 100 : ℝ) * (t / t ^ 3) + 18 * ((1 : ℝ) / t ^ 3)) := by ring
          _ = maj t := by rw [h1, h2, h3]
      exact (mul_le_mul_of_nonneg_right hE1_t hwd_nn).trans (hprod.trans hsim.le)
    have hmaj_eval : ∫ t in q..y, maj t ≤
        (K / Real.log q) * ((94 / 1000 : ℝ) / Real.sqrt q + (184 / 100 : ℝ) / q + 9 / q ^ 2) := by
      let Ant : ℝ → ℝ := fun t ↦ (K / Real.log q) *
        (-((94 / 1000 : ℝ) * t ^ (-(1 / 2 : ℝ)) + (184 / 100 : ℝ) * t ^ (-(1 : ℝ)) + 9 * t ^ (-(2 : ℝ))))
      have hd : ∀ t ∈ Set.uIcc q y, HasDerivAt Ant (maj t) t := by
        intro t ht
        rw [Set.uIcc_of_le hqy] at ht
        have ht_ne : t ≠ 0 := by linarith [ht.1]
        have hd1 := Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl ht_ne)
        have hd2 := Real.hasDerivAt_rpow_const (p := -(1 : ℝ)) (Or.inl ht_ne)
        have hd3 := Real.hasDerivAt_rpow_const (p := -(2 : ℝ)) (Or.inl ht_ne)
        have htot := (((hd1.const_mul (94 / 1000 : ℝ)).add (hd2.const_mul (184 / 100 : ℝ))).add
          (hd3.const_mul 9)).neg.const_mul (K / Real.log q)
        convert htot using 1
        dsimp [maj]
        simp only [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num,
          show -(1 : ℝ) - 1 = -(2 : ℝ) by norm_num,
          show -(2 : ℝ) - 1 = -(3 : ℝ) by norm_num]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hmaj_cont.intervalIntegrable_of_Icc hqy)]
      have hy_pos : 0 < y := by linarith
      have hy_nn :
          0 ≤ (94 / 1000 : ℝ) * y ^ (-(1 / 2 : ℝ)) + (184 / 100 : ℝ) * y ^ (-(1 : ℝ)) + 9 * y ^ (-(2 : ℝ)) := by
        positivity
      have hq_sqrt : q ^ (-(1 / 2 : ℝ)) = (Real.sqrt q)⁻¹ := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hq_pos.le]
      have hq_m1 : q ^ (-(1 : ℝ)) = q⁻¹ := Real.rpow_neg_one q
      have hq_m2 : q ^ (-(2 : ℝ)) = (q ^ 2)⁻¹ := by
        rw [Real.rpow_neg hq_pos.le, Real.rpow_two]
      have hdiff_le : Ant y - Ant q ≤ (K / Real.log q) *
          ((94 / 1000 : ℝ) / Real.sqrt q + (184 / 100 : ℝ) / q + 9 / q ^ 2) := by
        have hAnt_y_nonpos : Ant y ≤ 0 := by
          dsimp [Ant]
          exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hK_nn hlogq_pos.le) (neg_nonpos.mpr hy_nn)
        have hAnt_q_eq : -Ant q = (K / Real.log q) *
            ((94 / 1000 : ℝ) / Real.sqrt q + (184 / 100 : ℝ) / q + 9 / q ^ 2) := by
          dsimp [Ant]
          rw [hq_sqrt, hq_m1, hq_m2]
          simp only [div_eq_mul_inv]
          ring
        linarith
      exact hdiff_le
    have htri : |((∫ s in (0 : ℝ)..y, Chebyshev.psi s) - y ^ 2 / 2) * mertensWeight y -
          ((∫ s in (0 : ℝ)..q, Chebyshev.psi s) - q ^ 2 / 2) * mertensWeight q +
          ∫ t in q..y, ((∫ s in (0 : ℝ)..t, Chebyshev.psi s) - t ^ 2 / 2) * wd t| ≤
        |(∫ s in (0 : ℝ)..y, Chebyshev.psi s) - y ^ 2 / 2| * mertensWeight y +
          |(∫ s in (0 : ℝ)..q, Chebyshev.psi s) - q ^ 2 / 2| * mertensWeight q +
          |∫ t in q..y, ((∫ s in (0 : ℝ)..t, Chebyshev.psi s) - t ^ 2 / 2) * wd t| := by
      have hw_y : 0 ≤ mertensWeight y := (mertensWeight_pos (hq1.trans_le hqy)).le
      have hw_q : 0 ≤ mertensWeight q := (mertensWeight_pos hq1).le
      calc |((∫ s in (0 : ℝ)..y, Chebyshev.psi s) - y ^ 2 / 2) * mertensWeight y -
            ((∫ s in (0 : ℝ)..q, Chebyshev.psi s) - q ^ 2 / 2) * mertensWeight q +
            ∫ t in q..y, ((∫ s in (0 : ℝ)..t, Chebyshev.psi s) - t ^ 2 / 2) * wd t|
          ≤ |((∫ s in (0 : ℝ)..y, Chebyshev.psi s) - y ^ 2 / 2) * mertensWeight y -
              ((∫ s in (0 : ℝ)..q, Chebyshev.psi s) - q ^ 2 / 2) * mertensWeight q| +
            |∫ t in q..y, ((∫ s in (0 : ℝ)..t, Chebyshev.psi s) - t ^ 2 / 2) * wd t| := abs_add_le _ _
        _ ≤ (|((∫ s in (0 : ℝ)..y, Chebyshev.psi s) - y ^ 2 / 2) * mertensWeight y| +
              |((∫ s in (0 : ℝ)..q, Chebyshev.psi s) - q ^ 2 / 2) * mertensWeight q|) +
            |∫ t in q..y, ((∫ s in (0 : ℝ)..t, Chebyshev.psi s) - t ^ 2 / 2) * wd t| := by
            gcongr; exact abs_sub _ _
        _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hw_y, abs_of_nonneg hw_q]
    unfold mertensPsiTailUB
    dsimp [K] at hmaj_eval
    linarith [h_abs1, h_abs_int, hmaj_eval]
  -- Take `y → ∞`:
  have hint2 := integrableOn_mertensPsiTail_of_rh hRH hq
  have hlim_abs : Tendsto
      (fun y : ℝ ↦ |∫ t in q..y, (Chebyshev.psi t - t) * mertensWeight t|)
      atTop (𝓝 |mertensPsiTail q|) :=
    (intervalIntegral_tendsto_integral_Ioi q hint2 tendsto_id).abs
  have hlim_bd : Tendsto (fun y : ℝ ↦
      |(∫ s in (0 : ℝ)..y, Chebyshev.psi s) - y ^ 2 / 2| * mertensWeight y +
        mertensPsiTailUB q) atTop (𝓝 (mertensPsiTailUB q)) := by
    have hzero : Tendsto (fun y : ℝ ↦
        |(∫ s in (0 : ℝ)..y, Chebyshev.psi s) - y ^ 2 / 2| * mertensWeight y)
        atTop (𝓝 0) := by
      have hdom : Tendsto (fun y : ℝ ↦ y ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_ge_atTop (100 : ℝ)] with y hy
      have hy_pos : 0 < y := by linarith
      have hlogy : 1 ≤ Real.log y := by
        have := Real.log_le_log (Real.exp_pos 1)
          (by linarith [Real.exp_one_lt_d9] : (Real.exp 1 : ℝ) ≤ y)
        rwa [Real.log_exp] at this
      have hE1 : psi1ErrRH y ≤ (1 / 2 : ℝ) * y ^ ((3 : ℝ) / 2) := psi1ErrRH_le_half_rpow hy
      have hw : mertensWeight y ≤ 2 / y ^ 2 := by
        unfold mertensWeight
        have h1 : Real.log y + 1 ≤ 2 * (Real.log y) ^ 2 := by nlinarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_pos_of_pos hy_pos, hlogy]
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (mertensWeight_pos (by linarith)).le)]
      have h1 := mul_le_mul (abs_psi1_sub_half_sq_le_psi1ErrRH hRH (by linarith)) hw
        (mertensWeight_pos (by linarith)).le (psi1ErrRH_pos hy_pos.le).le
      have h2 : psi1ErrRH y * (2 / y ^ 2) ≤ y ^ ((3 : ℝ) / 2) / y ^ 2 := by
        have := mul_le_mul_of_nonneg_right hE1 (by positivity : 0 ≤ (2 : ℝ) / y ^ 2)
        linarith [show ((1 / 2 : ℝ) * y ^ ((3 : ℝ) / 2)) * (2 / y ^ 2) =
          y ^ ((3 : ℝ) / 2) / y ^ 2 by ring]
      have h3 : y ^ ((3 : ℝ) / 2) / y ^ 2 = y ^ (-(1 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast y 2, ← Real.rpow_neg hy_pos.le,
          ← Real.rpow_add hy_pos]
        norm_num
      linarith [h1, h2, h3, Real.rpow_nonneg hy_pos.le (-(1 / 2 : ℝ))]
    simpa only [zero_add] using hzero.add tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hlim_abs hlim_bd
    (eventually_ge_atTop q |>.mono fun y hy ↦ hbound_y y hy)

/-! ### 4. Explicit RH Abel Lower Bound on $\sum_{y < p \le q} p^{-2}$ -/

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.mpr ⟨by positivity,
    by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]⟩

private lemma psiErrRH_le_pow_sum {u : ℝ} (hu : 0 ≤ u) :
    psiErrRH u ≤ (2 * Real.sqrt (47 / 1000 : ℝ)) * u ^ ((3 : ℝ) / 4) +
      (2 * Real.sqrt (184 / 100 : ℝ) + (94 / 1000 : ℝ)) * Real.sqrt u +
      (2 * Real.sqrt 18 + (184 / 100 : ℝ)) := by
  have h1 : 0 ≤ (47 / 1000 : ℝ) * u ^ ((3 : ℝ) / 2) := by positivity
  have h2 : 0 ≤ (184 / 100 : ℝ) * u := by positivity
  have hsqrt_le : Real.sqrt (psi1ErrRH u) ≤
      Real.sqrt ((47 / 1000 : ℝ) * u ^ ((3 : ℝ) / 2)) +
        Real.sqrt ((184 / 100 : ℝ) * u) + Real.sqrt 18 := by
    unfold psi1ErrRH
    calc Real.sqrt ((47 / 1000 : ℝ) * u ^ ((3 : ℝ) / 2) + (184 / 100 : ℝ) * u + 18)
        ≤ Real.sqrt ((47 / 1000 : ℝ) * u ^ ((3 : ℝ) / 2) + (184 / 100 : ℝ) * u) + Real.sqrt 18 :=
          sqrt_add_le_sqrt_add_sqrt (add_nonneg h1 h2) (by norm_num)
      _ ≤ Real.sqrt ((47 / 1000 : ℝ) * u ^ ((3 : ℝ) / 2)) +
            Real.sqrt ((184 / 100 : ℝ) * u) + Real.sqrt 18 := by
          gcongr; exact sqrt_add_le_sqrt_add_sqrt h1 h2
  have hr1 : Real.sqrt ((47 / 1000 : ℝ) * u ^ ((3 : ℝ) / 2)) =
      Real.sqrt (47 / 1000 : ℝ) * u ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (u ^ ((3 : ℝ) / 2)),
      ← Real.rpow_mul hu, show ((3 : ℝ) / 2) * (1 / 2) = 3 / 4 by norm_num]
  have hr2 : Real.sqrt ((184 / 100 : ℝ) * u) = Real.sqrt (184 / 100 : ℝ) * Real.sqrt u :=
    Real.sqrt_mul (by norm_num) _
  unfold psiErrRH
  linarith

private lemma abs_theta_sub_id_le_of_rh (hRH : RiemannHypothesis) {u : ℝ} (hu : 100 ≤ u) :
    |Chebyshev.theta u - u| ≤
      (2 * Real.sqrt (47 / 1000 : ℝ)) * u ^ ((3 : ℝ) / 4) +
        (2 * Real.sqrt (184 / 100 : ℝ) + (94 / 1000 : ℝ) + (739 / 100 : ℝ)) * Real.sqrt u +
        (2 * Real.sqrt 18 + (184 / 100 : ℝ)) := by
  have hu0 : 0 ≤ u := by linarith
  have hψ := abs_psi_sub_id_le_psiErrRH hRH hu
  have hψ_ub := (psiErrRH_le_pow_sum hu0)
  have hθ_le := PaperLib.LSeries.theta_le_psi u
  have hψ_sub_θ := PaperLib.LSeries.psi_sub_theta_le (x := u) (by linarith)
  have hlog4_6 : Real.log 4 + 6 ≤ (739 / 100 : ℝ) := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  rw [abs_le] at hψ ⊢
  have hrt_nn : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  constructor <;> nlinarith

/-- Explicit RH lower bound on `∑_{y < p ≤ q} 1 / p²` (purely closed-form in `y, q`). -/
@[expose] noncomputable def abelS2LB (y q : ℝ) : ℝ :=
  let c34 : ℝ := 2 * Real.sqrt (47 / 1000 : ℝ)
  let c12_y : ℝ := 2 * Real.sqrt (184 / 100 : ℝ) + (94 / 1000 : ℝ)
  let c12 : ℝ := c12_y + (739 / 100 : ℝ)
  let c0 : ℝ := 2 * Real.sqrt 18 + (184 / 100 : ℝ)
  let main : ℝ := (1 / (y * Real.log y) - 1 / (y * (Real.log y) ^ 2)) -
    (1 / (q * Real.log q) - 1 / (q * (Real.log q) ^ 2))
  let int_err : ℝ := ((2 + 1 / Real.log y) / Real.log y) *
    (c34 * (4 / 5 : ℝ) * y ^ (-(5 / 4 : ℝ)) + c12 * (2 / 3 : ℝ) * y ^ (-(3 / 2 : ℝ)) +
      c0 * (1 / 2 : ℝ) * y ^ (-(2 : ℝ)))
  let bd_q : ℝ :=
    (c34 * q ^ (-(5 / 4 : ℝ)) + c12 * q ^ (-(3 / 2 : ℝ)) + c0 * q ^ (-(2 : ℝ))) / Real.log q
  let bd_y : ℝ :=
    (c34 * y ^ (-(5 / 4 : ℝ)) + c12_y * y ^ (-(3 / 2 : ℝ)) + c0 * y ^ (-(2 : ℝ))) / Real.log y
  main - int_err - bd_q - bd_y

/-- `abelS2LB y q` is monotone nondecreasing in `q` on `[y, ∞)` when `100 ≤ y`. -/
theorem abelS2LB_mono_right {y q₁ q₂ : ℝ} (hy : 100 ≤ y) (hq₁ : y ≤ q₁) (h12 : q₁ ≤ q₂) :
    abelS2LB y q₁ ≤ abelS2LB y q₂ := by
  have hq₁_100 : 100 ≤ q₁ := hy.trans hq₁
  have hq₁_pos : 0 < q₁ := by linarith
  have hq₂_pos : 0 < q₂ := by linarith
  have hl1 : 2 < Real.log q₁ := by
    have he2 : Real.exp 2 < 100 := by
      have he := Real.exp_one_lt_d9
      have hep := Real.exp_pos 1
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) (he2.trans_le hq₁_100)
  have hl1_pos : 0 < Real.log q₁ := by linarith
  have hl2_pos : 0 < Real.log q₂ := hl1_pos.trans_le (Real.log_le_log hq₁_pos h12)
  have hF_antitone : 1 / (q₂ * Real.log q₂) - 1 / (q₂ * (Real.log q₂) ^ 2) ≤
      1 / (q₁ * Real.log q₁) - 1 / (q₁ * (Real.log q₁) ^ 2) := by
    let Fneg : ℝ → ℝ := fun t ↦ -(1 / (t * Real.log t) - 1 / (t * (Real.log t) ^ 2))
    let Fderiv : ℝ → ℝ := fun t ↦ 1 / (t ^ 2 * Real.log t) - 2 / (t ^ 2 * (Real.log t) ^ 3)
    have hd : ∀ t ∈ Set.Icc q₁ q₂, HasDerivWithinAt Fneg (Fderiv t) (Set.Icc q₁ q₂) t := by
      intro t ht
      have ht_ge : 100 ≤ t := hq₁_100.trans ht.1
      have ht_pos : 0 < t := by linarith
      have hlt : 2 < Real.log t := hl1.trans_le (Real.log_le_log hq₁_pos ht.1)
      have hlogt : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
      have h1 : HasDerivAt (fun u ↦ u * Real.log u) (Real.log t + 1) t := by
        have h := (hasDerivAt_id' t).mul hlogt
        convert h using 1; field_simp [ht_pos.ne']
      have h2 : HasDerivAt (fun u ↦ u * (Real.log u) ^ 2) ((Real.log t) ^ 2 + 2 * Real.log t) t := by
        have hsq := hlogt.pow 2
        have h := (hasDerivAt_id' t).mul hsq
        convert h using 1
        simp only [Pi.pow_apply]
        field_simp [ht_pos.ne']
        ring
      have hd1 := ((hasDerivAt_const t (1 : ℝ)).div h1 (by positivity)).hasDerivWithinAt
        (s := Set.Icc q₁ q₂)
      have hd2 := ((hasDerivAt_const t (1 : ℝ)).div h2 (by positivity)).hasDerivWithinAt
        (s := Set.Icc q₁ q₂)
      convert (hd1.sub hd2).neg using 1
      dsimp [Fderiv]
      field_simp [ht_pos.ne', (by positivity : Real.log t ≠ 0)]
      ring
    have hnn : ∀ t ∈ Set.Icc q₁ q₂, 0 ≤ Fderiv t := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlt : 2 < Real.log t := hl1.trans_le (Real.log_le_log hq₁_pos ht.1)
      dsimp [Fderiv]
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
      have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      have hlog2 : 2 ≤ (Real.log t) ^ 2 := by nlinarith
      nlinarith [mul_pos ht2_pos (by linarith : 0 < Real.log t)]
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc q₁ q₂)
      (fun t ht ↦ (hd t ht).continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ hnn t (interior_subset ht))
    have hle := hmono ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12
    dsimp [Fneg] at hle
    linarith
  have hlog_mono : Real.log q₁ ≤ Real.log q₂ := Real.log_le_log hq₁_pos h12
  have hpow1 : q₂ ^ (-(5 / 4 : ℝ)) ≤ q₁ ^ (-(5 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hq₁_pos h12 (by norm_num)
  have hpow2 : q₂ ^ (-(3 / 2 : ℝ)) ≤ q₁ ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hq₁_pos h12 (by norm_num)
  have hpow3 : q₂ ^ (-(2 : ℝ)) ≤ q₁ ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hq₁_pos h12 (by norm_num)
  have hbd_q_mono :
      (2 * Real.sqrt (47 / 1000 : ℝ) * q₂ ^ (-(5 / 4 : ℝ)) +
        (2 * Real.sqrt (184 / 100 : ℝ) + 94 / 1000 + 739 / 100) * q₂ ^ (-(3 / 2 : ℝ)) +
        (2 * Real.sqrt 18 + 184 / 100) * q₂ ^ (-(2 : ℝ))) / Real.log q₂ ≤
      (2 * Real.sqrt (47 / 1000 : ℝ) * q₁ ^ (-(5 / 4 : ℝ)) +
        (2 * Real.sqrt (184 / 100 : ℝ) + 94 / 1000 + 739 / 100) * q₁ ^ (-(3 / 2 : ℝ)) +
        (2 * Real.sqrt 18 + 184 / 100) * q₁ ^ (-(2 : ℝ))) / Real.log q₁ := by
    exact div_le_div₀ (by positivity) (by gcongr) hl1_pos hlog_mono
  unfold abelS2LB
  linarith

/-- Under `RiemannHypothesis`, `abelS2LB y q ≤ ∑_{y < p ≤ q} 1 / p²` for all `100 ≤ y ≤ q`. -/
theorem abelS2LB_le_sum_Ioc_inv_sq_of_rh (hRH : RiemannHypothesis) {y q : ℝ}
    (hy : 100 ≤ y) (hyq : y ≤ q) :
    abelS2LB y q ≤
      ∑ p ∈ (Nat.primesLE ⌊q⌋₊).filter (fun p : ℕ ↦ y < (p : ℝ)), 1 / (p : ℝ) ^ 2 := by
  have hy1 : 1 < y := by linarith
  have hy0 : 0 < y := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos hy1
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq1
  let c : ℕ → ℝ := fun k ↦ if k.Prime then Real.log (k : ℝ) else 0
  let g : ℝ → ℝ := fun t ↦ (t ^ 2 * Real.log t)⁻¹
  let h : ℝ → ℝ := fun t ↦ (2 * Real.log t + 1) / (t ^ 3 * (Real.log t) ^ 2)
  have hc_sum : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = Chebyshev.theta t := fun t ↦ by
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have hg_deriv : ∀ t ∈ Set.Icc y q, HasDerivAt g (-h t) t := by
    intro t ht
    have ht1 : 1 < t := hy1.trans_le ht.1
    have ht0 : 0 < t := by linarith
    have hlt : 0 < Real.log t := Real.log_pos ht1
    have hprod : HasDerivAt (fun u : ℝ ↦ u ^ 2 * Real.log u) (2 * t * Real.log t + t) t := by
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      convert hsq.mul (Real.hasDerivAt_log ht0.ne') using 1
      field_simp [ht0.ne']
    have hinv := hprod.inv (mul_ne_zero (pow_ne_zero 2 ht0.ne') hlt.ne')
    convert hinv using 1
    dsimp [h]
    field_simp [ht0.ne', hlt.ne']
  have hh_cont : ContinuousOn h (Set.Icc y q) := by
    intro t ht
    have ht1 : 1 < t := hy1.trans_le ht.1
    have ht0 : 0 < t := by linarith
    have hlt : 0 < Real.log t := Real.log_pos ht1
    exact (((Real.continuousAt_log ht0.ne').const_mul 2).add continuousAt_const).div
      ((continuousAt_id.pow 3).mul ((Real.continuousAt_log ht0.ne').pow 2))
      (mul_ne_zero (pow_ne_zero 3 ht0.ne') (pow_ne_zero 2 hlt.ne')) |>.continuousWithinAt
  have hdg_int : IntegrableOn (deriv g) (Set.Icc y q) :=
    hh_cont.neg.integrableOn_Icc.congr_fun
      (fun t ht ↦ ((hg_deriv t ht).deriv).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c hy0.le hyq
    (fun t ht ↦ (hg_deriv t ht).differentiableAt) hdg_int
  have hsum_eq : ∑ p ∈ (Nat.primesLE ⌊q⌋₊).filter (fun p : ℕ ↦ y < (p : ℝ)), 1 / (p : ℝ) ^ 2 =
      ∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊q⌋₊, g k * c k := by
    have hset : (Nat.primesLE ⌊q⌋₊).filter (fun p : ℕ ↦ y < (p : ℝ)) =
        (Finset.Ioc ⌊y⌋₊ ⌊q⌋₊).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Ioc]
      refine ⟨fun ⟨⟨hpq, hp⟩, hpy⟩ ↦ ⟨⟨Nat.floor_lt hy0.le |>.mpr hpy, hpq⟩, hp⟩,
        fun ⟨⟨hpy, hpq⟩, hp⟩ ↦ ⟨⟨hpq, hp⟩, (Nat.floor_lt hy0.le).mp hpy⟩⟩
    rw [hset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [g, c]
    split_ifs with hk
    · have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk.one_lt
      have hk0 : (k : ℝ) ≠ 0 := by linarith
      have hlk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos hk1).ne'
      field_simp
    · ring
  have hint_theta : ∫ t in Set.Ioc y q, deriv g t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      -(∫ t in y..q, Chebyshev.theta t * h t) := by
    rw [intervalIntegral.integral_of_le hyq, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [(hg_deriv t (Set.Ioc_subset_Icc_self ht)).deriv, hc_sum]
    ring
  have htheta_int : IntervalIntegrable (fun t : ℝ ↦ Chebyshev.theta t * h t) volume y q := by
    have hθ_cont : IntegrableOn Chebyshev.theta (Set.Icc y q) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := Chebyshev.theta q)).mono'
        Chebyshev.theta_mono.measurable.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
          rw [Real.norm_of_nonneg (Chebyshev.theta_nonneg t)]
          exact Chebyshev.theta_mono ht.2)
    have hprod := hθ_cont.bdd_mul (c := (2 * Real.log q + 1) / (y ^ 3 * (Real.log y) ^ 2))
      (hh_cont.aestronglyMeasurable measurableSet_Icc)
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
        have ht0 : 0 < t := by linarith [ht.1]
        have hlt : 0 < Real.log t := Real.log_pos (hy1.trans_le ht.1)
        rw [Real.norm_of_nonneg (by dsimp [h]; positivity)]
        dsimp [h]
        gcongr <;> [exact ht.2; exact ht.1; exact ht.1])
    have hprod_on : IntegrableOn (fun t ↦ Chebyshev.theta t * h t) (Set.Ioc y q) :=
      IntegrableOn.mono_set (hprod.congr (ae_of_all _ fun _ ↦ mul_comm _ _)) Set.Ioc_subset_Icc_self
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hyq).mpr hprod_on
  have hid_int : IntervalIntegrable (fun t : ℝ ↦ t * h t) volume y q :=
    ((continuousOn_id : ContinuousOn (fun t : ℝ ↦ t) (Set.Icc y q)).mul hh_cont).intervalIntegrable_of_Icc hyq
  -- Split `θ t = t + (θ t - t)` in `g q * θ q - g y * θ y + ∫ y..q θ t * h t`:
  have hmain_id : g q * q - g y * y + ∫ t in y..q, t * h t =
      ∫ t in y..q, (t ^ 2 * Real.log t)⁻¹ := by
    have hinv_id : g y * y - g q * q = (y * Real.log y)⁻¹ - (q * Real.log q)⁻¹ := by
      dsimp [g]; field_simp [hy0.ne', hq0.ne', hlogy_pos.ne', hlogq_pos.ne']
    have hpart : (y * Real.log y)⁻¹ - (q * Real.log q)⁻¹ =
        ∫ t in y..q, mertensWeight t := by
      have hd : ∀ t ∈ Set.uIcc y q,
          HasDerivAt (fun u : ℝ ↦ -(u * Real.log u)⁻¹) (mertensWeight t) t := by
        intro t ht
        rw [Set.uIcc_of_le hyq] at ht
        have h := (hasDerivAt_inv_mul_log (hy1.trans_le ht.1)).neg
        rw [neg_neg] at h
        exact h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuousOn_mertensWeight hy1 hyq).intervalIntegrable_of_Icc hyq)]
      ring
    have hg_cont : ContinuousOn g (Set.Icc y q) := by
      intro t ht
      have ht1 : 1 < t := hy1.trans_le ht.1
      have ht0 : 0 < t := by linarith
      have hlt1 : 0 < Real.log t := Real.log_pos ht1
      exact ((continuousAt_id.pow 2).mul (Real.continuousAt_log ht0.ne')).inv₀
        (mul_ne_zero (pow_ne_zero 2 ht0.ne') hlt1.ne') |>.continuousWithinAt
    have hsplit : ∀ t ∈ Set.Icc y q, t * h t = mertensWeight t + g t := by
      intro t ht
      have ht1 : 1 < t := hy1.trans_le ht.1
      have ht0 : 0 < t := by linarith
      have hlt : 0 < Real.log t := Real.log_pos ht1
      dsimp [h, g]; unfold mertensWeight
      field_simp [ht0.ne', hlt.ne']; ring
    have heq_int : ∫ t in y..q, t * h t =
        (∫ t in y..q, mertensWeight t) + ∫ t in y..q, g t := by
      rw [← intervalIntegral.integral_add
        ((continuousOn_mertensWeight hy1 hyq).intervalIntegrable_of_Icc hyq)
        (hg_cont.intervalIntegrable_of_Icc hyq)]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hyq] at ht
      exact hsplit t ht
    rw [heq_int, ← hpart]
    linarith [hinv_id]
  have hmain_lb : (1 / (y * Real.log y) - 1 / (y * (Real.log y) ^ 2)) -
      (1 / (q * Real.log q) - 1 / (q * (Real.log q) ^ 2)) ≤ ∫ t in y..q, g t := by
    let F : ℝ → ℝ := fun t ↦ -(1 / (t * Real.log t) - 1 / (t * (Real.log t) ^ 2))
    let F' : ℝ → ℝ := fun t ↦ g t - 2 / (t ^ 2 * (Real.log t) ^ 3)
    have hd : ∀ t ∈ Set.uIcc y q, HasDerivAt F (F' t) t := by
      intro t ht
      rw [Set.uIcc_of_le hyq] at ht
      have ht1 : 1 < t := hy1.trans_le ht.1
      have ht0 : 0 < t := by linarith
      have hlt : 0 < Real.log t := Real.log_pos ht1
      have hlogt : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
      have h1 : HasDerivAt (fun u ↦ u * Real.log u) (Real.log t + 1) t := by
        convert (hasDerivAt_id' t).mul hlogt using 1; field_simp [ht0.ne']
      have h2 : HasDerivAt (fun u ↦ u * (Real.log u) ^ 2) ((Real.log t) ^ 2 + 2 * Real.log t) t := by
        convert (hasDerivAt_id' t).mul (hlogt.pow 2) using 1
        simp only [Pi.pow_apply]
        field_simp [ht0.ne']
        ring
      have hd1 := (hasDerivAt_const t (1 : ℝ)).div h1 (mul_ne_zero ht0.ne' hlt.ne')
      have hd2 := (hasDerivAt_const t (1 : ℝ)).div h2 (mul_ne_zero ht0.ne' (pow_ne_zero 2 hlt.ne'))
      convert (hd1.sub hd2).neg using 1
      dsimp [F', g]
      field_simp [ht0.ne', hlt.ne']
      ring
    have hF'_cont : ContinuousOn F' (Set.Icc y q) := by
      intro t ht
      have ht1 : 1 < t := hy1.trans_le ht.1
      have ht0 : 0 < t := by linarith
      have hlt : 0 < Real.log t := Real.log_pos ht1
      have hg_at : ContinuousAt g t :=
        ((continuousAt_id.pow 2).mul (Real.continuousAt_log ht0.ne')).inv₀
          (mul_ne_zero (pow_ne_zero 2 ht0.ne') hlt.ne')
      have h2_at : ContinuousAt (fun u : ℝ ↦ 2 / (u ^ 2 * (Real.log u) ^ 3)) t :=
        continuousAt_const.div ((continuousAt_id.pow 2).mul ((Real.continuousAt_log ht0.ne').pow 3))
          (mul_ne_zero (pow_ne_zero 2 ht0.ne') (pow_ne_zero 3 hlt.ne'))
      exact (hg_at.sub h2_at).continuousWithinAt
    have hg_cont : ContinuousOn g (Set.Icc y q) := by
      intro t ht
      have ht1 : 1 < t := hy1.trans_le ht.1
      have ht0 : 0 < t := by linarith
      have hlt : 0 < Real.log t := Real.log_pos ht1
      exact ((continuousAt_id.pow 2).mul (Real.continuousAt_log ht0.ne')).inv₀
        (mul_ne_zero (pow_ne_zero 2 ht0.ne') hlt.ne') |>.continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hF'_cont.intervalIntegrable_of_Icc hyq)
    have hmono : ∫ t in y..q, F' t ≤ ∫ t in y..q, g t :=
      intervalIntegral.integral_mono_on hyq (hF'_cont.intervalIntegrable_of_Icc hyq)
        (hg_cont.intervalIntegrable_of_Icc hyq) fun t ht ↦ by
        dsimp [F']
        have ht0 : 0 < t := by linarith [ht.1]
        have hlt : 0 < Real.log t := Real.log_pos (hy1.trans_le ht.1)
        linarith [show (0 : ℝ) ≤ 2 / (t ^ 2 * (Real.log t) ^ 3) by positivity]
    dsimp [F] at hftc
    linarith
  -- Now bound the error pieces `(θ(q)-q)*g q`, `-(θ(y)-y)*g y`, and `∫ y..q (θ(t)-t)*h(t)`:
  let c34 : ℝ := 2 * Real.sqrt (47 / 1000 : ℝ)
  let c12_y : ℝ := 2 * Real.sqrt (184 / 100 : ℝ) + (94 / 1000 : ℝ)
  let c12 : ℝ := c12_y + (739 / 100 : ℝ)
  let c0 : ℝ := 2 * Real.sqrt 18 + (184 / 100 : ℝ)
  have hbd_q_piece : -((c34 * q ^ (-(5 / 4 : ℝ)) + c12 * q ^ (-(3 / 2 : ℝ)) +
        c0 * q ^ (-(2 : ℝ))) / Real.log q) ≤ (Chebyshev.theta q - q) * g q := by
    have hθq := (abs_le.mp (abs_theta_sub_id_le_of_rh hRH (hy.trans hyq))).1
    have hdiv_pow : (c34 * q ^ ((3 : ℝ) / 4) + c12 * Real.sqrt q + c0) * g q =
        (c34 * q ^ (-(5 / 4 : ℝ)) + c12 * q ^ (-(3 / 2 : ℝ)) + c0 * q ^ (-(2 : ℝ))) / Real.log q := by
      have hr34 : q ^ ((3 : ℝ) / 4) / q ^ 2 = q ^ (-(5 / 4 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast q 2, ← Real.rpow_neg hq0.le, ← Real.rpow_add hq0]; norm_num
      have hr12 : Real.sqrt q / q ^ 2 = q ^ (-(3 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_natCast q 2, ← Real.rpow_neg hq0.le,
          ← Real.rpow_add hq0]; norm_num
      have hr0 : (1 : ℝ) / q ^ 2 = q ^ (-(2 : ℝ)) := by
        rw [one_div, ← Real.rpow_natCast q 2, ← Real.rpow_neg hq0.le]
        norm_num
      dsimp [g]
      calc (c34 * q ^ ((3 : ℝ) / 4) + c12 * Real.sqrt q + c0) * (q ^ 2 * Real.log q)⁻¹
          = (c34 * (q ^ ((3 : ℝ) / 4) / q ^ 2) + c12 * (Real.sqrt q / q ^ 2) +
              c0 * ((1 : ℝ) / q ^ 2)) / Real.log q := by field_simp [hq0.ne', hlogq_pos.ne']
        _ = _ := by rw [hr34, hr12, hr0]
    have hθq_neg : -(c34 * q ^ ((3 : ℝ) / 4) + c12 * Real.sqrt q + c0) ≤
        Chebyshev.theta q - q := by
      dsimp [c34, c12, c12_y, c0]
      exact hθq
    have hg_nn : 0 ≤ g q := by dsimp [g]; positivity
    linarith [mul_le_mul_of_nonneg_right hθq_neg hg_nn, hdiv_pow]
  have hbd_y_piece : -((c34 * y ^ (-(5 / 4 : ℝ)) + c12_y * y ^ (-(3 / 2 : ℝ)) +
        c0 * y ^ (-(2 : ℝ))) / Real.log y) ≤ -((Chebyshev.theta y - y) * g y) := by
    have hψy := (abs_le.mp (abs_psi_sub_id_le_psiErrRH hRH hy)).2
    have hθψ := PaperLib.LSeries.theta_le_psi y
    have hsum := psiErrRH_le_pow_sum hy0.le
    have hθy_ub : Chebyshev.theta y - y ≤ c34 * y ^ ((3 : ℝ) / 4) + c12_y * Real.sqrt y + c0 := by
      calc Chebyshev.theta y - y ≤ Chebyshev.psi y - y := sub_le_sub_right hθψ y
        _ ≤ psiErrRH y := hψy
        _ ≤ c34 * y ^ ((3 : ℝ) / 4) + c12_y * Real.sqrt y + c0 := by
          dsimp [c34, c12_y, c0]
          exact hsum
    have hdiv_pow : (c34 * y ^ ((3 : ℝ) / 4) + c12_y * Real.sqrt y + c0) * g y =
        (c34 * y ^ (-(5 / 4 : ℝ)) + c12_y * y ^ (-(3 / 2 : ℝ)) + c0 * y ^ (-(2 : ℝ))) / Real.log y := by
      have hr34 : y ^ ((3 : ℝ) / 4) / y ^ 2 = y ^ (-(5 / 4 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast y 2, ← Real.rpow_neg hy0.le, ← Real.rpow_add hy0]; norm_num
      have hr12 : Real.sqrt y / y ^ 2 = y ^ (-(3 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_natCast y 2, ← Real.rpow_neg hy0.le,
          ← Real.rpow_add hy0]; norm_num
      have hr0 : (1 : ℝ) / y ^ 2 = y ^ (-(2 : ℝ)) := by
        rw [one_div, ← Real.rpow_natCast y 2, ← Real.rpow_neg hy0.le]
        norm_num
      dsimp [g]
      calc (c34 * y ^ ((3 : ℝ) / 4) + c12_y * Real.sqrt y + c0) * (y ^ 2 * Real.log y)⁻¹
          = (c34 * (y ^ ((3 : ℝ) / 4) / y ^ 2) + c12_y * (Real.sqrt y / y ^ 2) +
              c0 * ((1 : ℝ) / y ^ 2)) / Real.log y := by field_simp [hy0.ne', hlogy_pos.ne']
        _ = _ := by rw [hr34, hr12, hr0]
    have hg_nn : 0 ≤ g y := by dsimp [g]; positivity
    linarith [mul_le_mul_of_nonneg_right hθy_ub hg_nn, hdiv_pow]
  have hbd_int_piece : -(((2 + 1 / Real.log y) / Real.log y) *
        (c34 * (4 / 5 : ℝ) * y ^ (-(5 / 4 : ℝ)) + c12 * (2 / 3 : ℝ) * y ^ (-(3 / 2 : ℝ)) +
          c0 * (1 / 2 : ℝ) * y ^ (-(2 : ℝ)))) ≤ ∫ t in y..q, (Chebyshev.theta t - t) * h t := by
    let maj : ℝ → ℝ := fun t ↦ ((2 + 1 / Real.log y) / Real.log y) *
      (c34 * t ^ (-(9 / 4 : ℝ)) + c12 * t ^ (-(5 / 2 : ℝ)) + c0 * t ^ (-(3 : ℝ)))
    have hmaj_cont : ContinuousOn maj (Set.Icc y q) := by
      refine ContinuousOn.const_mul ?_ _
      refine (((continuousOn_id.rpow continuousOn_const fun t ht ↦
          Or.inl (by linarith [ht.1] : (0 : ℝ) < t).ne').const_mul _).add
        ((continuousOn_id.rpow continuousOn_const fun t ht ↦
          Or.inl (by linarith [ht.1] : (0 : ℝ) < t).ne').const_mul _)).add
        ((continuousOn_id.rpow continuousOn_const fun t ht ↦
          Or.inl (by linarith [ht.1] : (0 : ℝ) < t).ne').const_mul _)
    have hneg_mono : ∫ t in y..q, (-maj t) ≤ ∫ t in y..q, (Chebyshev.theta t - t) * h t := by
      have hdiff_int : IntervalIntegrable (fun t ↦ (Chebyshev.theta t - t) * h t) volume y q := by
        simpa [sub_mul] using htheta_int.sub hid_int
      refine intervalIntegral.integral_mono_on hyq (hmaj_cont.neg.intervalIntegrable_of_Icc hyq)
        hdiff_int fun t ht ↦ ?_
      have ht100 : 100 ≤ t := hy.trans ht.1
      have ht_pos : 0 < t := by linarith
      have hlt_ge : Real.log y ≤ Real.log t := Real.log_le_log hy0 ht.1
      have hlt_pos : 0 < Real.log t := by linarith
      have hh_pos : 0 ≤ h t := by dsimp [h]; positivity
      have hh_le : h t ≤ ((2 + 1 / Real.log y) / Real.log y) / t ^ 3 := by
        have heq : h t = ((2 + 1 / Real.log t) / Real.log t) / t ^ 3 := by
          dsimp [h]; field_simp [ht_pos.ne', hlt_pos.ne']
        rw [heq]
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg ht_pos.le 3)
        have hnum : 2 + 1 / Real.log t ≤ 2 + 1 / Real.log y := by gcongr
        exact div_le_div₀ (by positivity) hnum hlogy_pos hlt_ge
      have hθt := (abs_le.mp (abs_theta_sub_id_le_of_rh hRH ht100)).1
      have hθt_neg : -(c34 * t ^ ((3 : ℝ) / 4) + c12 * Real.sqrt t + c0) ≤ Chebyshev.theta t - t := by
        dsimp [c34, c12, c12_y, c0]; exact hθt
      have hmul : -(c34 * t ^ ((3 : ℝ) / 4) + c12 * Real.sqrt t + c0) * h t ≤
          (Chebyshev.theta t - t) * h t :=
        mul_le_mul_of_nonneg_right hθt_neg hh_pos
      have herr_nn : 0 ≤ c34 * t ^ ((3 : ℝ) / 4) + c12 * Real.sqrt t + c0 := by positivity
      have hmaj_eq : (c34 * t ^ ((3 : ℝ) / 4) + c12 * Real.sqrt t + c0) *
          (((2 + 1 / Real.log y) / Real.log y) / t ^ 3) = maj t := by
        have hr1 : t ^ ((3 : ℝ) / 4) / t ^ 3 = t ^ (-(9 / 4 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_natCast t 3, ← Real.rpow_neg ht_pos.le,
            ← Real.rpow_add ht_pos]; norm_num
        have hr2 : Real.sqrt t / t ^ 3 = t ^ (-(5 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_natCast t 3,
            ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]; norm_num
        have hr3 : (1 : ℝ) / t ^ 3 = t ^ (-(3 : ℝ)) := by
          rw [one_div, ← Real.rpow_natCast t 3, ← Real.rpow_neg ht_pos.le]
          norm_num
        dsimp [maj]
        calc (c34 * t ^ ((3 : ℝ) / 4) + c12 * Real.sqrt t + c0) *
              (((2 + 1 / Real.log y) / Real.log y) / t ^ 3)
            = ((2 + 1 / Real.log y) / Real.log y) *
                (c34 * (t ^ ((3 : ℝ) / 4) / t ^ 3) + c12 * (Real.sqrt t / t ^ 3) +
                  c0 * ((1 : ℝ) / t ^ 3)) := by ring
          _ = maj t := by rw [hr1, hr2, hr3]
      have h2 := mul_le_mul_of_nonneg_left hh_le herr_nn
      linarith
    have hmaj_eval : ∫ t in y..q, maj t ≤ ((2 + 1 / Real.log y) / Real.log y) *
        (c34 * (4 / 5 : ℝ) * y ^ (-(5 / 4 : ℝ)) + c12 * (2 / 3 : ℝ) * y ^ (-(3 / 2 : ℝ)) +
          c0 * (1 / 2 : ℝ) * y ^ (-(2 : ℝ))) := by
      let Ant : ℝ → ℝ := fun t ↦ ((2 + 1 / Real.log y) / Real.log y) *
        (-(c34 * (4 / 5 : ℝ) * t ^ (-(5 / 4 : ℝ)) + c12 * (2 / 3 : ℝ) * t ^ (-(3 / 2 : ℝ)) +
          c0 * (1 / 2 : ℝ) * t ^ (-(2 : ℝ))))
      have hd : ∀ t ∈ Set.uIcc y q, HasDerivAt Ant (maj t) t := by
        intro t ht
        rw [Set.uIcc_of_le hyq] at ht
        have ht_ne : t ≠ 0 := by linarith [ht.1]
        have hd1 := Real.hasDerivAt_rpow_const (p := -(5 / 4 : ℝ)) (Or.inl ht_ne)
        have hd2 := Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl ht_ne)
        have hd3 := Real.hasDerivAt_rpow_const (p := -(2 : ℝ)) (Or.inl ht_ne)
        have htot := (((hd1.const_mul (c34 * (4 / 5 : ℝ))).add
          (hd2.const_mul (c12 * (2 / 3 : ℝ)))).add
          (hd3.const_mul (c0 * (1 / 2 : ℝ)))).neg.const_mul ((2 + 1 / Real.log y) / Real.log y)
        convert htot using 1
        dsimp [maj]
        simp only [show -(5 / 4 : ℝ) - 1 = -(9 / 4 : ℝ) by norm_num,
          show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num,
          show -(2 : ℝ) - 1 = -(3 : ℝ) by norm_num]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hmaj_cont.intervalIntegrable_of_Icc hyq)]
      have hq_nn : 0 ≤ c34 * (4 / 5 : ℝ) * q ^ (-(5 / 4 : ℝ)) +
          c12 * (2 / 3 : ℝ) * q ^ (-(3 / 2 : ℝ)) + c0 * (1 / 2 : ℝ) * q ^ (-(2 : ℝ)) := by positivity
      have hfac_nn : 0 ≤ (2 + 1 / Real.log y) / Real.log y := by positivity
      have hAnt_q_nonpos : Ant q ≤ 0 := by
        dsimp [Ant]
        exact mul_nonpos_of_nonneg_of_nonpos hfac_nn (neg_nonpos.mpr hq_nn)
      have hAnt_y_eq : -Ant y = ((2 + 1 / Real.log y) / Real.log y) *
          (c34 * (4 / 5 : ℝ) * y ^ (-(5 / 4 : ℝ)) + c12 * (2 / 3 : ℝ) * y ^ (-(3 / 2 : ℝ)) +
            c0 * (1 / 2 : ℝ) * y ^ (-(2 : ℝ))) := by
        dsimp [Ant]
        ring
      linarith
    rw [intervalIntegral.integral_neg] at hneg_mono
    linarith
  have hdecomp : g q * Chebyshev.theta q - g y * Chebyshev.theta y +
      ∫ t in y..q, Chebyshev.theta t * h t =
      (g q * q - g y * y + ∫ t in y..q, t * h t) +
        (Chebyshev.theta q - q) * g q - (Chebyshev.theta y - y) * g y +
        ∫ t in y..q, (Chebyshev.theta t - t) * h t := by
    have hsub_int : ∫ t in y..q, (Chebyshev.theta t - t) * h t =
        (∫ t in y..q, Chebyshev.theta t * h t) - ∫ t in y..q, t * h t := by
      simpa [sub_mul] using intervalIntegral.integral_sub htheta_int hid_int
    rw [hsub_int]
    ring
  rw [hsum_eq, habel, hc_sum q, hc_sum y, hint_theta]
  have hf_eq_g : g q * Chebyshev.theta q - g y * Chebyshev.theta y -
      -(∫ t in y..q, Chebyshev.theta t * h t) =
      g q * Chebyshev.theta q - g y * Chebyshev.theta y +
        ∫ t in y..q, Chebyshev.theta t * h t := by ring
  rw [hf_eq_g, hdecomp, hmain_id]
  unfold abelS2LB
  dsimp only [c34, c12, c12_y, c0] at hbd_q_piece hbd_y_piece hbd_int_piece
  linarith

end MathPapers.RobinLagariasDivisorBounds
