module

public import RobinLagariasDivisorBounds.RobinTheorem
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.RamanujanSoldner
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ExplicitPsiBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSums
import PaperLib.NumberTheory.PrimeCounting.ModifiedMertens.NicolasOscillation

/-!
# Lagarias's Inequality and Its Equivalence to the Riemann Hypothesis

This module formalizes Lagarias's (2002) elementary reformulation of Robin's criterion:
* Forward direction (`lagarias_eq_at_one`, `lagarias_strict_of_rh`, `lagarias_inequality_of_rh`):
  combining `CertLagarias` for `2 ≤ n ≤ 5040` with DeTemple's lower bound
  `log(n + 1/2) + γ < H_n` (`e^γ n log log n < e^{H_n} log H_n`) and `RobinTheorem` for `n > 5040`.
* Converse direction (`exists_lagarias_counterexample_of_not_rh`):
  if `¬ RiemannHypothesis`, Nicolas's `Ω_+` oscillation of `modifiedMertensRem` applied to
  `N = lcmUpto ⌊y⌋₊` yields infinitely many counterexamples violating Lagarias's upper bound
  `H_n + e^{H_n} log H_n ≤ e^γ n log log n (1 + 6 / log n)`.
* Equivalences (`lagarias_iff_riemannHypothesis`, `lagarias_strict_iff_riemannHypothesis`,
  `robin_iff_lagarias`).

Every declaration in this module depends strictly on Lean's standard axioms
`[propext, Classical.choice, Quot.sound]`, without importing any `Pillars`,
`RobinCriterion`, or `PaperLib.NumberTheory.LSeries.RiemannHypothesis` modules.
-/

open Finset Real
open scoped ArithmeticFunction ArithmeticFunction.sigma

public section

namespace MathPapers.RobinLagariasDivisorBounds

/-! ### 1. Forward Comparison Between Robin and Lagarias Bounds -/

/-- For every `n ≥ 3`, DeTemple's inequality gives
`e^γ · n · log log n < H_n + e^{H_n} · log H_n`. -/
theorem exp_gamma_mul_log_log_lt_lagarias_rhs {n : ℕ} (hn : 3 ≤ n) :
    Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) <
      (harmonic n : ℝ) + Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    have he1 : Real.exp 1 < (n : ℝ) := by
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) he1
  have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog_gt1
  have hde := Real.one_div_24_mul_sq_succ_lt_deTempleSeq_sub_eulerMascheroniConstant n
  have hde_pos : 0 < 1 / (24 * ((n : ℝ) + 1) ^ 2) := by positivity
  have hde_def : Real.deTempleSeq n = (harmonic n : ℝ) - Real.log ((n : ℝ) + 1 / 2) := rfl
  have hHn_gt : Real.log ((n : ℝ) + 1 / 2) + Real.eulerMascheroniConstant < (harmonic n : ℝ) := by
    linarith [hde, hde_def]
  have hlogn_lt : Real.log (n : ℝ) < Real.log ((n : ℝ) + 1 / 2) :=
    Real.log_lt_log hn_pos (by linarith)
  have hHn_gt_log : Real.log (n : ℝ) + Real.eulerMascheroniConstant < (harmonic n : ℝ) := by
    linarith
  have hγ_pos : 0 < Real.eulerMascheroniConstant := by linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hlog_lt_Hn : Real.log (n : ℝ) < (harmonic n : ℝ) := by linarith
  have hHn_pos : 0 < (harmonic n : ℝ) := by linarith
  have hexp_lt : Real.exp Real.eulerMascheroniConstant * (n : ℝ) < Real.exp (harmonic n : ℝ) := by
    have heq : Real.exp Real.eulerMascheroniConstant * (n : ℝ) =
        Real.exp (Real.log (n : ℝ) + Real.eulerMascheroniConstant) := by
      rw [Real.exp_add, Real.exp_log hn_pos, mul_comm]
    rw [heq]
    exact Real.exp_lt_exp.mpr hHn_gt_log
  have hlog_lt : Real.log (Real.log (n : ℝ)) < Real.log (harmonic n : ℝ) :=
    Real.log_lt_log (by linarith) hlog_lt_Hn
  have hmul_lt : Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) <
      Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) :=
    mul_lt_mul' hexp_lt.le hlog_lt hloglog_pos.le (Real.exp_pos _)
  linarith

/-- Equality holds in Lagarias's inequality at `n = 1`: `σ(1) = 1 = H_1 + e^{H_1} log H_1`. -/
theorem lagarias_eq_at_one :
    ((σ 1 1 : ℕ) : ℝ) = (harmonic 1 : ℝ) + Real.exp (harmonic 1 : ℝ) * Real.log (harmonic 1 : ℝ) := by
  simp [ArithmeticFunction.sigma_apply, harmonic]

/-- **Strict Lagarias inequality under RH** for all `n ≥ 2`:
`σ(n) < H_n + e^{H_n} log H_n`. -/
theorem lagarias_strict_of_rh (hRH : RiemannHypothesis) {n : ℕ} (hn : 2 ≤ n) :
    ((σ 1 n : ℕ) : ℝ) < (harmonic n : ℝ) + Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) := by
  rcases le_or_gt n 5040 with hle | hgt
  · exact sigma_lt_lagarias_of_Icc_2_5040 hn hle
  · exact (robin_inequality_of_rh hRH hgt).trans (exp_gamma_mul_log_log_lt_lagarias_rhs (by omega))

/-- **Lagarias's inequality under RH** for all `n ≥ 1`:
`σ(n) ≤ H_n + e^{H_n} log H_n`. -/
theorem lagarias_inequality_of_rh (hRH : RiemannHypothesis) {n : ℕ} (hn : 1 ≤ n) :
    ((σ 1 n : ℕ) : ℝ) ≤ (harmonic n : ℝ) + Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact lagarias_eq_at_one.le
  · exact (lagarias_strict_of_rh hRH hgt).le

/-! ### 2. Asymptotic Upper Bound on `H_n + e^{H_n} log H_n` and Nicolas Oscillation Converse -/

/-- Unconditional upper bound for all `n ≥ 100`:
`H_n + e^{H_n} log H_n ≤ e^γ · n · log log n · (1 + 6 / log n)`. -/
theorem lagarias_rhs_le_exp_gamma_mul_one_add {n : ℕ} (hn : 100 ≤ n) :
    (harmonic n : ℝ) + Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) ≤
      Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) *
        (1 + 6 / Real.log (n : ℝ)) := by
  have hn_r : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_gt4 : (4 : ℝ) < Real.log (n : ℝ) := by
    have hexp4 : Real.exp 4 < 100 := by
      have he4 : Real.exp (4 : ℝ) = Real.exp 1 ^ 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [he4]
      exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
    rw [← Real.log_exp 4]
    exact Real.log_lt_log (Real.exp_pos 4) (hexp4.trans_le hn_r)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hloglog_gt : (1386 / 1000 : ℝ) < Real.log (Real.log (n : ℝ)) := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hl4 : (1386 / 1000 : ℝ) < Real.log 4 := by linarith [log_two_gt_1T]
    exact hl4.trans (Real.log_lt_log (by norm_num) hlogn_gt4)
  have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  -- DeTemple upper bound on `H_n`
  have hde := Real.deTempleSeq_sub_eulerMascheroniConstant_lt_one_div_24_mul_sq (by omega : 1 ≤ n)
  have hde_def : Real.deTempleSeq n = (harmonic n : ℝ) - Real.log ((n : ℝ) + 1 / 2) := rfl
  have hlog_add : Real.log ((n : ℝ) + 1 / 2) ≤ Real.log (n : ℝ) + 1 / (2 * (n : ℝ)) := by
    have heq : (n : ℝ) + 1 / 2 = (n : ℝ) * (1 + 1 / (2 * (n : ℝ))) := by
      field_simp [hn_pos.ne']
    rw [heq, Real.log_mul hn_pos.ne' (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (2 * (n : ℝ)))]
  have hδ_le : 1 / (2 * (n : ℝ)) + 1 / (24 * (n : ℝ) ^ 2) ≤ 1 / (n : ℝ) := by
    have h1 : 1 / (24 * (n : ℝ) ^ 2) ≤ 1 / (2 * (n : ℝ)) := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      nlinarith
    have h2 : 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) = 1 / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    linarith
  have hHn_ub : (harmonic n : ℝ) ≤ Real.log (n : ℝ) + Real.eulerMascheroniConstant + 1 / (n : ℝ) := by
    linarith [hde, hde_def]
  have hHn_pos : 0 < (harmonic n : ℝ) := by
    have hde2 := Real.one_div_24_mul_sq_succ_lt_deTempleSeq_sub_eulerMascheroniConstant n
    have hγ_pos : 0 < Real.eulerMascheroniConstant := by linarith [Real.one_half_lt_eulerMascheroniConstant]
    have h1 : Real.log ((n : ℝ) + 1 / 2) ≥ 0 := Real.log_nonneg (by linarith)
    have hde2' : Real.log ((n : ℝ) + 1 / 2) + Real.eulerMascheroniConstant < (harmonic n : ℝ) := by
      linarith [hde2, hde_def, show (0 : ℝ) < 1 / (24 * ((n : ℝ) + 1) ^ 2) by positivity]
    linarith
  -- Compare `1 / n` to `1 / (5 * log n)`
  have hlogn_le_sq : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h := Real.log_rpow hn_pos (1 / 2 : ℝ)
    rw [← Real.sqrt_eq_rpow] at h
    have hsub := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
    linarith
  have h10_sq : (10 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hinv_n_le : 1 / (n : ℝ) ≤ 1 / (5 * Real.log (n : ℝ)) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    have hnsq : (10 : ℝ) * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      nlinarith [Real.mul_self_sqrt hn_pos.le]
    linarith
  -- Bound `log H_n ≤ log log n * (1 + 1 / log n)`
  have hlogHn_ub : Real.log (harmonic n : ℝ) ≤
      Real.log (Real.log (n : ℝ)) * (1 + 1 / Real.log (n : ℝ)) := by
    have hHn_ratio : (harmonic n : ℝ) ≤ Real.log (n : ℝ) * (1 + 1 / Real.log (n : ℝ)) := by
      have hγ_lt : Real.eulerMascheroniConstant + 1 / (n : ℝ) ≤ 1 := by
        linarith [Real.eulerMascheroniConstant_lt_two_thirds,
          show 1 / (n : ℝ) ≤ 1 / (100 : ℝ) by exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn_r]
      have heq_mul : Real.log (n : ℝ) * (1 + 1 / Real.log (n : ℝ)) = Real.log (n : ℝ) + 1 := by
        field_simp [hlogn_pos.ne']
      linarith
    have h1 : Real.log (harmonic n : ℝ) ≤
        Real.log (Real.log (n : ℝ) * (1 + 1 / Real.log (n : ℝ))) :=
      Real.log_le_log hHn_pos hHn_ratio
    rw [Real.log_mul hlogn_pos.ne' (by positivity)] at h1
    have h2 : Real.log (1 + 1 / Real.log (n : ℝ)) ≤ 1 / Real.log (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / Real.log (n : ℝ))]
    have h3 : Real.log (Real.log (n : ℝ)) + 1 / Real.log (n : ℝ) ≤
        Real.log (Real.log (n : ℝ)) + Real.log (Real.log (n : ℝ)) * (1 / Real.log (n : ℝ)) := by
      nlinarith [show 1 / Real.log (n : ℝ) ≤ Real.log (Real.log (n : ℝ)) * (1 / Real.log (n : ℝ)) by
        nlinarith [hloglog_gt, show (0 : ℝ) ≤ 1 / Real.log (n : ℝ) by positivity]]
    calc Real.log (harmonic n : ℝ)
        ≤ Real.log (Real.log (n : ℝ)) + Real.log (1 + 1 / Real.log (n : ℝ)) := h1
      _ ≤ Real.log (Real.log (n : ℝ)) + 1 / Real.log (n : ℝ) := add_le_add le_rfl h2
      _ ≤ Real.log (Real.log (n : ℝ)) + Real.log (Real.log (n : ℝ)) * (1 / Real.log (n : ℝ)) := h3
      _ = Real.log (Real.log (n : ℝ)) * (1 + 1 / Real.log (n : ℝ)) := by ring
  -- Bound `exp H_n ≤ e^γ * n * (1 + 2 / (5 * log n))`
  have hexpHn_ub : Real.exp (harmonic n : ℝ) ≤
      Real.exp Real.eulerMascheroniConstant * (n : ℝ) * (1 + 2 / (5 * Real.log (n : ℝ))) := by
    have hexp1 : Real.exp (harmonic n : ℝ) ≤
        Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.exp (1 / (n : ℝ)) := by
      have heq : Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.exp (1 / (n : ℝ)) =
          Real.exp (Real.log (n : ℝ) + Real.eulerMascheroniConstant + 1 / (n : ℝ)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hn_pos]
        ring
      rw [heq]
      exact Real.exp_le_exp.mpr hHn_ub
    have h1sub : 1 - 1 / (n : ℝ) ≤ Real.exp (-(1 / (n : ℝ))) := by
      linarith [Real.add_one_le_exp (-(1 / (n : ℝ)))]
    have hexp_inv : Real.exp (1 / (n : ℝ)) ≤ 1 + 2 / (n : ℝ) := by
      rw [show (1 / (n : ℝ)) = -(-(1 / (n : ℝ))) by ring, Real.exp_neg]
      have h1_lt : 0 < 1 - 1 / (n : ℝ) := by
        have : 1 / (n : ℝ) ≤ 1 / (100 : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn_r
        linarith
      have hinv : (Real.exp (-(1 / (n : ℝ))))⁻¹ ≤ (1 - 1 / (n : ℝ))⁻¹ :=
        inv_anti₀ h1_lt h1sub
      have hle2 : (1 - 1 / (n : ℝ))⁻¹ ≤ 1 + 2 / (n : ℝ) := by
        set u : ℝ := 1 / (n : ℝ)
        have hu_nn : 0 ≤ u := by positivity
        have hu_le : u ≤ 1 / 100 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn_r
        have h2u : 2 / (n : ℝ) = 2 * u := by simp only [u]; ring
        rw [h2u, inv_eq_one_div, div_le_iff₀ h1_lt]
        nlinarith
      linarith
    have hexp_log : Real.exp (1 / (n : ℝ)) ≤ 1 + 2 / (5 * Real.log (n : ℝ)) := by
      have h2le : 2 / (n : ℝ) ≤ 2 / (5 * Real.log (n : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left hinv_n_le (by norm_num : (0 : ℝ) ≤ 2)
        have heq1 : 2 * (1 / (n : ℝ)) = 2 / (n : ℝ) := by ring
        have heq2 : 2 * (1 / (5 * Real.log (n : ℝ))) = 2 / (5 * Real.log (n : ℝ)) := by ring
        linarith
      linarith
    exact hexp1.trans (mul_le_mul_of_nonneg_left hexp_log (by positivity))
  -- Product `exp H_n * log H_n`
  have hprod_ub : Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) ≤
      Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) *
        (1 + 2 / Real.log (n : ℝ)) := by
    have hlogHn_nn : 0 ≤ Real.log (harmonic n : ℝ) := by
      have : 1 ≤ (harmonic n : ℝ) := by
        have hde2 := Real.one_div_24_mul_sq_succ_lt_deTempleSeq_sub_eulerMascheroniConstant n
        have hde_def2 : Real.deTempleSeq n = (harmonic n : ℝ) - Real.log ((n : ℝ) + 1 / 2) := rfl
        have hγ_pos : 0 < Real.eulerMascheroniConstant := by linarith [Real.one_half_lt_eulerMascheroniConstant]
        have hlog1 : 1 ≤ Real.log ((n : ℝ) + 1 / 2) := by
          have : Real.exp 1 < (n : ℝ) + 1 / 2 := by linarith [Real.exp_one_lt_d9]
          conv_lhs => rw [← Real.log_exp 1]
          exact (Real.log_lt_log (Real.exp_pos 1) this).le
        linarith [show (0 : ℝ) < 1 / (24 * ((n : ℝ) + 1) ^ 2) by positivity]
      exact Real.log_nonneg this
    have hmul := mul_le_mul hexpHn_ub hlogHn_ub hlogHn_nn (by positivity)
    have hquad : (1 + 2 / (5 * Real.log (n : ℝ))) * (1 + 1 / Real.log (n : ℝ)) ≤
        1 + 2 / Real.log (n : ℝ) := by
      set u : ℝ := 1 / Real.log (n : ℝ)
      have hu_nn : 0 ≤ u := by positivity
      have hu_le : u ≤ 1 / 4 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogn_gt4.le
      have hL : (1 + 2 / (5 * Real.log (n : ℝ))) * (1 + 1 / Real.log (n : ℝ)) =
          (1 + 2 / 5 * u) * (1 + u) := by simp only [u]; ring
      have hR : 1 + 2 / Real.log (n : ℝ) = 1 + 2 * u := by simp only [u]; ring
      rw [hL, hR]
      nlinarith
    calc Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ)
        ≤ Real.exp Real.eulerMascheroniConstant * (n : ℝ) * (1 + 2 / (5 * Real.log (n : ℝ))) *
            (Real.log (Real.log (n : ℝ)) * (1 + 1 / Real.log (n : ℝ))) := hmul
      _ = Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) *
            ((1 + 2 / (5 * Real.log (n : ℝ))) * (1 + 1 / Real.log (n : ℝ))) := by ring
      _ ≤ Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) *
            (1 + 2 / Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hquad (by positivity)
  -- Linear term `H_n ≤ 4 * e^γ * n * log log n / log n`
  have hexp_γ_gt : (157 / 100 : ℝ) < Real.exp Real.eulerMascheroniConstant := by
    have h1 := Real.add_one_le_exp Real.eulerMascheroniConstant
    linarith [Real.one_half_lt_eulerMascheroniConstant, eulerMascheroni_gt_577215]
  have hHn_rem : (harmonic n : ℝ) ≤
      Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) *
        (4 / Real.log (n : ℝ)) := by
    have hHn_2log : (harmonic n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have : Real.eulerMascheroniConstant + 1 / (n : ℝ) ≤ 1 := by
        linarith [Real.eulerMascheroniConstant_lt_two_thirds,
          show 1 / (n : ℝ) ≤ 1 / (100 : ℝ) by exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn_r]
      linarith
    have hlog_sq : (Real.log (n : ℝ)) ^ 2 ≤ 4 * (n : ℝ) := by
      have h := pow_le_pow_left₀ hlogn_pos.le hlogn_le_sq 2
      rw [mul_pow, Real.sq_sqrt hn_pos.le] at h
      linarith
    have hprod_lb : (2 : ℝ) < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ)) := by
      nlinarith
    rw [← mul_div_assoc, le_div_iff₀ hlogn_pos]
    have hlog_mul : (harmonic n : ℝ) * Real.log (n : ℝ) ≤ 2 * (Real.log (n : ℝ)) ^ 2 := by nlinarith
    have h8n : 2 * (Real.log (n : ℝ)) ^ 2 ≤ 8 * (n : ℝ) := by linarith
    have h4prod : 8 * (n : ℝ) ≤
        Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) * 4 := by
      have h := mul_le_mul_of_nonneg_right hprod_lb.le (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ))
      linarith [show (Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ))) * (4 * (n : ℝ)) =
        Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) * 4 by ring]
    linarith
  calc (harmonic n : ℝ) + Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ)
      ≤ Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) *
          (4 / Real.log (n : ℝ)) +
        Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) *
          (1 + 2 / Real.log (n : ℝ)) := add_le_add hHn_rem hprod_ub
    _ = Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) *
          (1 + 6 / Real.log (n : ℝ)) := by ring

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 := hf0 a (Finset.mem_insert_self a s)
    have ha1 := hf1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, f i ≤ 1 := fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi)
    have ih' := ih hs0 hs1
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hs0
    have hprod_ge := mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr ha1)
    nlinarith

private lemma sum_Ioc_one_div_sq_le_aux {k₀ : ℕ} (hk : 1 ≤ k₀) :
    ∀ n : ℕ, k₀ ≤ n →
      ∑ m ∈ Finset.Ioc k₀ n, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (k₀ : ℝ) - 1 / (n : ℝ) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with hEq | hlt
    · have : k₀ = n + 1 := by omega
      subst this
      simp
    · have hkn : k₀ ≤ n := by omega
      have ih' := ih hkn
      have hsucc : Finset.Ioc k₀ (n + 1) = insert (n + 1) (Finset.Ioc k₀ n) := by
        ext m
        simp only [Finset.mem_Ioc, Finset.mem_insert]
        omega
      have hnotmem : n + 1 ∉ Finset.Ioc k₀ n := by simp
      rw [hsucc, Finset.sum_insert hnotmem]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
        have hdiff : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) = 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
          have hnp1 : (n : ℝ) + 1 ≠ 0 := by positivity
          push_cast; field_simp [hn_pos.ne', hnp1]; ring
        rw [hdiff]
        refine div_le_div_of_nonneg_left (by norm_num) (mul_pos hn_pos hn1_pos) ?_
        push_cast; nlinarith
      linarith

private lemma sum_Ioc_one_div_sq_le {k₀ n : ℕ} (hk : 1 ≤ k₀) :
    ∑ m ∈ Finset.Ioc k₀ n, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (k₀ : ℝ) := by
  rcases le_or_gt k₀ n with hle | hgt
  · have h := sum_Ioc_one_div_sq_le_aux hk n hle
    have hn_nn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity

private lemma theta_ge_half_of_ge_750k {y : ℝ} (hy : (750000 : ℝ) ≤ y) :
    y / 2 ≤ Chebyshev.theta y := by
  have hy_pos : 0 < y := by linarith
  have hθ_ge : y * (1 - 1 / (2 * Real.log y)) ≤ Chebyshev.theta y :=
    ExplicitPrimeAbundancy.theta_ge_rosser_schoenfeld hy
  have hlogy_gt13 : (13 : ℝ) < Real.log y := by
    have hexp13 : Real.exp (13 : ℝ) < 750000 := by
      have he13 : Real.exp (13 : ℝ) = Real.exp 1 ^ 13 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [he13]
      exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
    rw [← Real.log_exp (13 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos 13) (hexp13.trans_le hy)
  have hfac : 1 / 2 ≤ 1 - 1 / (2 * Real.log y) := by
    have : 1 / (2 * Real.log y) ≤ 1 / (26 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  calc y / 2 = y * (1 / 2) := by ring
    _ ≤ y * (1 - 1 / (2 * Real.log y)) := mul_le_mul_of_nonneg_left hfac hy_pos.le
    _ ≤ Chebyshev.theta y := hθ_ge

private lemma lcmUpto_prod_tail_ge {y : ℝ} (hy : (750000 : ℝ) ≤ y) :
    1 - 3 / Real.sqrt y ≤
      ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ) ^ (Nat.log p ⌊y⌋₊ + 1)) := by
  have hy_pos : 0 < y := by linarith
  have hsqy_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
  have hsqy_gt : (866 : ℝ) < Real.sqrt y := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 866)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num; linarith)
  set nFloor : ℕ := ⌊y⌋₊
  have hnFloor_pos : 0 < nFloor := Nat.floor_pos.mpr (by linarith)
  let tailTerm : ℕ → ℝ := fun p ↦ 1 / (p : ℝ) ^ (Nat.log p nFloor + 1)
  have htail0 : ∀ p ∈ Nat.primesLE nFloor, 0 ≤ tailTerm p := fun _ _ ↦ by positivity
  have htail1 : ∀ p ∈ Nat.primesLE nFloor, tailTerm p ≤ 1 := fun p hp ↦ by
    have hp_pr := (Nat.mem_primesLE.mp hp).2
    have hpow1 : (1 : ℝ) ≤ (p : ℝ) ^ (Nat.log p nFloor + 1) :=
      one_le_pow₀ (by exact_mod_cast hp_pr.one_lt.le)
    exact div_le_one_of_le₀ hpow1 (by positivity)
  have hprod_lb : 1 - ∑ p ∈ Nat.primesLE nFloor, tailTerm p ≤
      ∏ p ∈ Nat.primesLE nFloor, (1 - tailTerm p) :=
    one_sub_sum_le_prod_one_sub _ _ htail0 htail1
  set k₀ : ℕ := ⌊Real.sqrt y⌋₊
  have hk₀_pos : 1 ≤ k₀ := Nat.floor_pos.mpr (by linarith)
  have hsplit : Nat.primesLE nFloor =
      (Nat.primesLE nFloor).filter (fun p ↦ p ≤ k₀) ∪
        (Nat.primesLE nFloor).filter (fun p ↦ k₀ < p) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases le_or_gt p k₀ with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint ((Nat.primesLE nFloor).filter (fun p ↦ p ≤ k₀))
      ((Nat.primesLE nFloor).filter (fun p ↦ k₀ < p)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hsum_lo : ∑ p ∈ (Nat.primesLE nFloor).filter (fun p ↦ p ≤ k₀), tailTerm p ≤ 1 / Real.sqrt y := by
    have hterm_le : ∀ p ∈ (Nat.primesLE nFloor).filter (fun p ↦ p ≤ k₀),
        tailTerm p ≤ 1 / y := fun p hp ↦ by
      have hp_mem := (Finset.mem_filter.mp hp).1
      have hp_pr := (Nat.mem_primesLE.mp hp_mem).2
      have hy_lt_succ : y < ((nFloor + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one y
      have hpow_ge : nFloor + 1 ≤ p ^ (Nat.log p nFloor + 1) :=
        Nat.lt_pow_succ_log_self hp_pr.one_lt nFloor
      have hpow_gt_y : y < ((p ^ (Nat.log p nFloor + 1) : ℕ) : ℝ) :=
        hy_lt_succ.trans_le (by exact_mod_cast hpow_ge)
      dsimp [tailTerm]
      push_cast at hpow_gt_y
      exact div_le_div_of_nonneg_left (by norm_num) hy_pos hpow_gt_y.le
    have hcard_le : ((Nat.primesLE nFloor).filter (fun p ↦ p ≤ k₀)).card ≤ k₀ := by
      have hsub : (Nat.primesLE nFloor).filter (fun p ↦ p ≤ k₀) ⊆ Finset.Icc 1 k₀ := by
        intro p hp
        simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Icc] at hp ⊢
        exact ⟨hp.1.2.pos, hp.2⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    have hk₀_le_sqy : (k₀ : ℝ) ≤ Real.sqrt y := Nat.floor_le hsqy_pos.le
    calc ∑ p ∈ (Nat.primesLE nFloor).filter (fun p ↦ p ≤ k₀), tailTerm p
        ≤ ∑ _ ∈ (Nat.primesLE nFloor).filter (fun p ↦ p ≤ k₀), (1 / y) := Finset.sum_le_sum hterm_le
      _ = (((Nat.primesLE nFloor).filter (fun p ↦ p ≤ k₀)).card : ℝ) * (1 / y) := by simp
      _ ≤ (k₀ : ℝ) * (1 / y) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
      _ ≤ Real.sqrt y * (1 / y) := mul_le_mul_of_nonneg_right hk₀_le_sqy (by positivity)
      _ = 1 / Real.sqrt y := by
        have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy_pos.le
        field_simp [hsqy_pos.ne', hy_pos.ne']
        nlinarith [hsq]
  have hsum_hi : ∑ p ∈ (Nat.primesLE nFloor).filter (fun p ↦ k₀ < p), tailTerm p ≤ 2 / Real.sqrt y := by
    have hterm_le : ∀ p ∈ (Nat.primesLE nFloor).filter (fun p ↦ k₀ < p),
        tailTerm p ≤ 1 / (p : ℝ) ^ 2 := fun p hp ↦ by
      have hp_mem := (Finset.mem_filter.mp hp).1
      have hp_le : p ≤ nFloor := (Nat.mem_primesLE.mp hp_mem).1
      have hp_pr : p.Prime := (Nat.mem_primesLE.mp hp_mem).2
      have hlog_ge1 : 1 ≤ Nat.log p nFloor :=
        (Nat.le_log_iff_pow_le hp_pr.one_lt (by omega : nFloor ≠ 0)).mpr (by rw [pow_one]; exact hp_le)
      dsimp [tailTerm]
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      refine div_le_div_of_nonneg_left (by norm_num) (pow_pos hp_pos 2) ?_
      exact pow_le_pow_right₀ (by exact_mod_cast hp_pr.one_lt.le) (by omega)
    have hsub : (Nat.primesLE nFloor).filter (fun p ↦ k₀ < p) ⊆ Finset.Ioc k₀ nFloor := by
      intro p hp
      simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Ioc] at hp ⊢
      exact ⟨hp.2, hp.1.1⟩
    have hsum1 := Finset.sum_le_sum hterm_le
    have hsum2 : ∑ p ∈ (Nat.primesLE nFloor).filter (fun p ↦ k₀ < p), (1 : ℝ) / (p : ℝ) ^ 2 ≤
        ∑ m ∈ Finset.Ioc k₀ nFloor, (1 : ℝ) / (m : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hsum3 := sum_Ioc_one_div_sq_le (n := nFloor) hk₀_pos
    have hk₀_lb : Real.sqrt y / 2 ≤ (k₀ : ℝ) := by
      have h1 : Real.sqrt y < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt y)
      have hk1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_pos
      linarith
    have hk₀_recip : 1 / (k₀ : ℝ) ≤ 2 / Real.sqrt y := by
      rw [div_le_div_iff₀ (by exact_mod_cast hk₀_pos) hsqy_pos]
      linarith
    linarith
  have hsum_split : ∑ p ∈ Nat.primesLE nFloor, tailTerm p =
      ∑ p ∈ (Nat.primesLE nFloor).filter (fun p ↦ p ≤ k₀), tailTerm p +
        ∑ p ∈ (Nat.primesLE nFloor).filter (fun p ↦ k₀ < p), tailTerm p := by
    conv_lhs => rw [hsplit, Finset.sum_union hdisj]
  have hsum_le : ∑ p ∈ Nat.primesLE nFloor, tailTerm p ≤ 3 / Real.sqrt y := by
    rw [hsum_split]
    linarith [show 1 / Real.sqrt y + 2 / Real.sqrt y = 3 / Real.sqrt y by ring]
  have hres : 1 - 3 / Real.sqrt y ≤ ∏ p ∈ Nat.primesLE nFloor, (1 - tailTerm p) := by linarith
  dsimp only [tailTerm] at hres
  exact hres

private lemma log_theta_div_log_psi_ge {y : ℝ} (hy : (750000 : ℝ) ≤ y) :
    1 - 1 / Real.sqrt y ≤ Real.log (Chebyshev.theta y) / Real.log (Chebyshev.psi y) := by
  have hy_pos : 0 < y := by linarith
  have hsqy_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
  have hθ_ge_half : y / 2 ≤ Chebyshev.theta y := theta_ge_half_of_ge_750k hy
  have hθ_ge_375k : (375000 : ℝ) ≤ Chebyshev.theta y := by linarith
  have hψ_sub_θ : Chebyshev.psi y - Chebyshev.theta y ≤ (22 / 10 : ℝ) * Real.sqrt y :=
    ExplicitPrimeAbundancy.psi_sub_theta_le_two_point_two_sqrt hy
  have hψ_pos : 0 < Chebyshev.psi y := by linarith [Chebyshev.theta_le_psi y]
  have hθ_pos : 0 < Chebyshev.theta y := by linarith
  have h12 : (12 : ℝ) ≤ Real.log (Chebyshev.psi y) := by
    have hexp12 : Real.exp (12 : ℝ) < 375000 := by
      have he12 : Real.exp (12 : ℝ) = Real.exp 1 ^ 12 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [he12]
      exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
    have hlt12 : 12 < Real.log (Chebyshev.theta y) := by
      rw [← Real.log_exp 12]
      exact Real.log_lt_log (Real.exp_pos 12) (hexp12.trans_le hθ_ge_375k)
    exact hlt12.le.trans (Real.log_le_log hθ_pos (Chebyshev.theta_le_psi y))
  have hlogψ_pos : 0 < Real.log (Chebyshev.psi y) := by linarith
  have hlog_sub_sqy : Real.log (Chebyshev.psi y) - Real.log (Chebyshev.theta y) ≤
      (44 / 10 : ℝ) / Real.sqrt y := by
    rw [← Real.log_div hψ_pos.ne' hθ_pos.ne']
    have hlog_div_le := Real.log_le_sub_one_of_pos (div_pos hψ_pos hθ_pos)
    have hdiv1 : Chebyshev.psi y / Chebyshev.theta y - 1 =
        (Chebyshev.psi y - Chebyshev.theta y) / Chebyshev.theta y := by
      field_simp [hθ_pos.ne']
    have hdiv2 : (Chebyshev.psi y - Chebyshev.theta y) / Chebyshev.theta y ≤
        (22 / 10 : ℝ) * Real.sqrt y / (y / 2) :=
      div_le_div₀ (by positivity) hψ_sub_θ (by positivity) hθ_ge_half
    have hdiv3 : (22 / 10 : ℝ) * Real.sqrt y / (y / 2) = (44 / 10 : ℝ) / Real.sqrt y := by
      have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy_pos.le
      field_simp [hy_pos.ne', hsqy_pos.ne']
      nlinarith [hsq]
    linarith
  have hfrac_le : (Real.log (Chebyshev.psi y) - Real.log (Chebyshev.theta y)) / Real.log (Chebyshev.psi y) ≤
      1 / Real.sqrt y := by
    have hnum_le : Real.log (Chebyshev.psi y) - Real.log (Chebyshev.theta y) ≤ (12 : ℝ) / Real.sqrt y := by
      have h : (44 / 10 : ℝ) / Real.sqrt y ≤ 12 / Real.sqrt y :=
        div_le_div_of_nonneg_right (by norm_num) hsqy_pos.le
      linarith
    calc (Real.log (Chebyshev.psi y) - Real.log (Chebyshev.theta y)) / Real.log (Chebyshev.psi y)
        ≤ ((12 : ℝ) / Real.sqrt y) / 12 := div_le_div₀ (by positivity) hnum_le (by norm_num) h12
      _ = 1 / Real.sqrt y := by ring
  have heq : Real.log (Chebyshev.theta y) / Real.log (Chebyshev.psi y) =
      1 - (Real.log (Chebyshev.psi y) - Real.log (Chebyshev.theta y)) / Real.log (Chebyshev.psi y) := by
    field_simp [hlogψ_pos.ne']; ring
  linarith

/-- **Lagarias oscillation under `¬ RiemannHypothesis`**: if `RiemannHypothesis` fails, then for
every threshold `M` there exists `n ≥ M` violating Lagarias's inequality. -/
theorem exists_lagarias_counterexample_of_not_rh (hNRH : ¬ RiemannHypothesis) (M : ℕ) :
    ∃ n : ℕ, M ≤ n ∧
      (harmonic n : ℝ) + Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) < ((σ 1 n : ℕ) : ℝ) := by
  obtain ⟨b, hb0, hb12, δ, hδ, hosc⟩ :=
    PaperLib.EulerProduct.exists_modifiedMertensRem_oscillation_of_not_rh hNRH
  let X : ℝ := max (max 750000 (2 * ((M : ℝ) + 100))) ((10 / δ + 1) ^ (1 / (1 / 2 - b)))
  obtain ⟨y, _, hXz, hzy, hy_osc, _⟩ := hosc X
  have hy_gt : X < y := hXz.trans hzy
  have hy750k : (750000 : ℝ) ≤ y := ((le_max_left _ _).trans (le_max_left _ _)).trans hy_gt.le
  have hy2M : 2 * ((M : ℝ) + 100) ≤ y := ((le_max_right _ _).trans (le_max_left _ _)).trans hy_gt.le
  have hy_rpow : (10 / δ + 1) ^ (1 / (1 / 2 - b)) < y :=
    (le_max_right _ _).trans_lt hy_gt
  have hy_pos : 0 < y := by linarith
  have hsqy_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
  have hsqy_gt : (866 : ℝ) < Real.sqrt y := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 866)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num; linarith)
  set nFloor : ℕ := ⌊y⌋₊
  set N : ℕ := Nat.lcmUpto nFloor
  have hN_pos : 0 < N := Nat.lcmUpto_pos nFloor
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have hlogN_eq_psi : Real.log (N : ℝ) = Chebyshev.psi y := by
    rw [Chebyshev.psi_eq_psi_coe_floor y, Chebyshev.psi_eq_log_lcmUpto]
  have hθ_ge_half : y / 2 ≤ Chebyshev.theta y := theta_ge_half_of_ge_750k hy750k
  have hψ_ge_half : y / 2 ≤ Chebyshev.psi y := hθ_ge_half.trans (Chebyshev.theta_le_psi y)
  have hN_ge_logN : Real.log (N : ℝ) ≤ (N : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (N : ℝ))]
  have hN100 : 100 ≤ N := by
    have hN_r : (100 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast hN_r
  have hMN : M ≤ N := by
    have hMN_r : (M : ℝ) ≤ (N : ℝ) := by linarith
    exact Nat.cast_le.mp hMN_r
  have hI_eq :
      (N.abundancyIndex : ℝ) =
        Real.exp (PaperLib.EulerProduct.mertensLogSum y) *
          ∏ p ∈ Nat.primesLE nFloor, (1 - 1 / (p : ℝ) ^ (Nat.log p nFloor + 1)) := by
    rw [Nat.abundancyIndex_eq_prod_primeFactors hN_ne, Nat.primeFactors_lcmUpto,
      Rat.cast_prod, PaperLib.EulerProduct.exp_mertensLogSum, ← Nat.primesLE_eq_filter_Icc_one,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_pr : p.Prime := (Nat.mem_primesLE.mp hp).2
    rw [Nat.factorization_lcmUpto nFloor hp_pr]
    exact hp_pr.cast_abundancyIndex_pow_eq_mul_one_sub (Nat.log p nFloor)
  have hprod_ge : 1 - 3 / Real.sqrt y ≤
      ∏ p ∈ Nat.primesLE nFloor, (1 - 1 / (p : ℝ) ^ (Nat.log p nFloor + 1)) :=
    lcmUpto_prod_tail_ge hy750k
  have hlogθ_ge : (1 : ℝ) ≤ Real.log (Chebyshev.theta y) := by
    have he1 : Real.exp 1 < Chebyshev.theta y := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact (Real.log_lt_log (Real.exp_pos 1) he1).le
  have hlog_ratio_ge : 1 - 1 / Real.sqrt y ≤
      Real.log (Chebyshev.theta y) / Real.log (Chebyshev.psi y) :=
    log_theta_div_log_psi_ge hy750k
  have hloglogN_pos : 0 < Real.log (Real.log (N : ℝ)) := by
    rw [hlogN_eq_psi]
    have hlogθ_pos : 0 < Real.log (Chebyshev.theta y) := by linarith
    exact hlogθ_pos.trans_le (Real.log_le_log (by linarith) (Chebyshev.theta_le_psi y))
  have hexp_rem : 1 + δ * y ^ (-b) ≤ Real.exp (PaperLib.EulerProduct.modifiedMertensRem y) :=
    (by linarith : 1 + δ * y ^ (-b) ≤ δ * y ^ (-b) + 1).trans
      ((Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr hy_osc.le))
  have hexp_mert_eq : Real.exp (PaperLib.EulerProduct.mertensLogSum y) =
      Real.exp Real.eulerMascheroniConstant * Real.log (Chebyshev.theta y) *
        Real.exp (PaperLib.EulerProduct.modifiedMertensRem y) := by
    rw [PaperLib.EulerProduct.mertensLogSum_eq_log_log_theta_add_modifiedMertensRem,
      Real.exp_add, Real.exp_add, Real.exp_log (by linarith : 0 < Real.log (Chebyshev.theta y))]
    ring
  have hrob_lb : Real.exp Real.eulerMascheroniConstant * (1 - 1 / Real.sqrt y) *
      (1 + δ * y ^ (-b)) * (1 - 3 / Real.sqrt y) ≤ N.robinQuotient := by
    rw [Nat.robinQuotient_def, hI_eq, hexp_mert_eq, hlogN_eq_psi]
    have hlogθ_pos : 0 < Real.log (Chebyshev.theta y) := by linarith
    have hlogψ_pos : 0 < Real.log (Chebyshev.psi y) :=
      hlogθ_pos.trans_le (Real.log_le_log (by linarith) (Chebyshev.theta_le_psi y))
    have hfac1 : Real.exp Real.eulerMascheroniConstant * (1 - 1 / Real.sqrt y) * (1 + δ * y ^ (-b)) ≤
        Real.exp Real.eulerMascheroniConstant *
          (Real.log (Chebyshev.theta y) / Real.log (Chebyshev.psi y)) *
          Real.exp (PaperLib.EulerProduct.modifiedMertensRem y) := by
      have h1 : Real.exp Real.eulerMascheroniConstant * (1 - 1 / Real.sqrt y) ≤
          Real.exp Real.eulerMascheroniConstant *
            (Real.log (Chebyshev.theta y) / Real.log (Chebyshev.psi y)) :=
        mul_le_mul_of_nonneg_left hlog_ratio_ge (Real.exp_pos _).le
      exact mul_le_mul h1 hexp_rem (by positivity) (by positivity)
    have h3_nn : 0 ≤ 1 - 3 / Real.sqrt y := by
      have : 3 / Real.sqrt y ≤ 3 / (866 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqy_gt.le
      linarith
    have heq_assoc :
        Real.exp Real.eulerMascheroniConstant * Real.log (Chebyshev.theta y) *
            Real.exp (PaperLib.EulerProduct.modifiedMertensRem y) *
            (∏ p ∈ Nat.primesLE nFloor, (1 - 1 / (p : ℝ) ^ (Nat.log p nFloor + 1))) /
          Real.log (Chebyshev.psi y) =
        (Real.exp Real.eulerMascheroniConstant *
            (Real.log (Chebyshev.theta y) / Real.log (Chebyshev.psi y)) *
            Real.exp (PaperLib.EulerProduct.modifiedMertensRem y)) *
          (∏ p ∈ Nat.primesLE nFloor, (1 - 1 / (p : ℝ) ^ (Nat.log p nFloor + 1))) := by ring
    rw [heq_assoc]
    exact mul_le_mul hfac1 hprod_ge h3_nn (by positivity)
  -- Compare with `1 + 6 / Real.log N`
  have hrpow_pos_exp : 0 < 1 / 2 - b := by linarith
  have hy_12_sub_b : 10 / δ + 1 < y ^ (1 / 2 - b) := by
    have hpow := Real.rpow_lt_rpow (by positivity) hy_rpow hrpow_pos_exp
    rw [← Real.rpow_mul (by positivity)] at hpow
    have hinv : 1 / (1 / 2 - b) * (1 / 2 - b) = 1 := one_div_mul_cancel hrpow_pos_exp.ne'
    rw [hinv, Real.rpow_one] at hpow
    exact hpow
  have hy_split : y ^ (1 / 2 - b) = Real.sqrt y * y ^ (-b) := by
    rw [Real.sqrt_eq_rpow, show (1 / 2 - b : ℝ) = 1 / 2 + (-b) by ring, Real.rpow_add hy_pos]
  have h10_lt : 10 / Real.sqrt y < δ * y ^ (-b) := by
    have hlt1 : 10 / δ < Real.sqrt y * y ^ (-b) := by linarith [hy_12_sub_b, hy_split]
    have hmul : 10 < Real.sqrt y * y ^ (-b) * δ := (div_lt_iff₀ hδ).mp hlt1
    have hlt2 : 10 < δ * Real.sqrt y * y ^ (-b) := by
      linarith [show Real.sqrt y * y ^ (-b) * δ = δ * Real.sqrt y * y ^ (-b) by ring]
    exact (div_lt_iff₀ hsqy_pos).mpr (by
      linarith [show δ * y ^ (-b) * Real.sqrt y = δ * Real.sqrt y * y ^ (-b) by ring])
  have hcomb_gt : 1 + 1 / Real.sqrt y <
      (1 - 1 / Real.sqrt y) * (1 + δ * y ^ (-b)) * (1 - 3 / Real.sqrt y) := by
    have hprod_13 : 1 - 4 / Real.sqrt y ≤ (1 - 1 / Real.sqrt y) * (1 - 3 / Real.sqrt y) := by
      have hsq_nn : 0 ≤ 3 / (Real.sqrt y) ^ 2 := by positivity
      have heq : (1 - 1 / Real.sqrt y) * (1 - 3 / Real.sqrt y) =
          1 - 4 / Real.sqrt y + 3 / (Real.sqrt y) ^ 2 := by ring
      linarith
    have hhalf : 1 / 2 ≤ 1 - 4 / Real.sqrt y := by
      have : 4 / Real.sqrt y ≤ 4 / (866 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqy_gt.le
      linarith
    have h1 : (1 - 4 / Real.sqrt y) * (1 + δ * y ^ (-b)) ≤
        (1 - 1 / Real.sqrt y) * (1 + δ * y ^ (-b)) * (1 - 3 / Real.sqrt y) := by
      have h := mul_le_mul_of_nonneg_right hprod_13 (by positivity : 0 ≤ 1 + δ * y ^ (-b))
      calc (1 - 4 / Real.sqrt y) * (1 + δ * y ^ (-b))
          ≤ ((1 - 1 / Real.sqrt y) * (1 - 3 / Real.sqrt y)) * (1 + δ * y ^ (-b)) := h
        _ = (1 - 1 / Real.sqrt y) * (1 + δ * y ^ (-b)) * (1 - 3 / Real.sqrt y) := by ring
    have h2 : 1 - 4 / Real.sqrt y + (1 / 2) * (δ * y ^ (-b)) ≤
        (1 - 4 / Real.sqrt y) * (1 + δ * y ^ (-b)) := by
      have := mul_le_mul_of_nonneg_right hhalf (by positivity : 0 ≤ δ * y ^ (-b))
      linarith
    have h4 : 4 / Real.sqrt y = 4 * (1 / Real.sqrt y) := by ring
    have h10 : 10 / Real.sqrt y = 10 * (1 / Real.sqrt y) := by ring
    linarith
  have h6_logN_le : 6 / Real.log (N : ℝ) ≤ 1 / Real.sqrt y := by
    rw [hlogN_eq_psi]
    have h1 : 6 / Chebyshev.psi y ≤ 6 / (y / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hψ_ge_half
    have h2 : 6 / (y / 2) ≤ 1 / Real.sqrt y := by
      have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy_pos.le
      rw [div_le_div_iff₀ (by positivity) hsqy_pos]
      nlinarith [hsq, hsqy_gt]
    linarith
  have hrob_strict : Real.exp Real.eulerMascheroniConstant * (1 + 6 / Real.log (N : ℝ)) < N.robinQuotient := by
    have h1 : Real.exp Real.eulerMascheroniConstant * (1 + 1 / Real.sqrt y) <
        Real.exp Real.eulerMascheroniConstant * (1 - 1 / Real.sqrt y) * (1 + δ * y ^ (-b)) *
          (1 - 3 / Real.sqrt y) := by
      have hmul := mul_lt_mul_of_pos_left hcomb_gt (Real.exp_pos Real.eulerMascheroniConstant)
      linarith [show Real.exp Real.eulerMascheroniConstant *
          ((1 - 1 / Real.sqrt y) * (1 + δ * y ^ (-b)) * (1 - 3 / Real.sqrt y)) =
        Real.exp Real.eulerMascheroniConstant * (1 - 1 / Real.sqrt y) * (1 + δ * y ^ (-b)) *
          (1 - 3 / Real.sqrt y) by ring]
    have h2 : Real.exp Real.eulerMascheroniConstant * (1 + 6 / Real.log (N : ℝ)) ≤
        Real.exp Real.eulerMascheroniConstant * (1 + 1 / Real.sqrt y) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    linarith
  -- Multiply by `N * log log N` and compare with `lagarias_rhs_le_exp_gamma_mul_one_add`
  have hden_pos : 0 < (N : ℝ) * Real.log (Real.log (N : ℝ)) := mul_pos (by positivity) hloglogN_pos
  have hsigma_gt :
      Real.exp Real.eulerMascheroniConstant * (N : ℝ) * Real.log (Real.log (N : ℝ)) *
          (1 + 6 / Real.log (N : ℝ)) <
        ((σ 1 N : ℕ) : ℝ) := by
    rw [Nat.robinQuotient_eq_sigma_div, lt_div_iff₀ hden_pos] at hrob_strict
    linarith [show Real.exp Real.eulerMascheroniConstant * (1 + 6 / Real.log (N : ℝ)) *
        ((N : ℝ) * Real.log (Real.log (N : ℝ))) =
      Real.exp Real.eulerMascheroniConstant * (N : ℝ) * Real.log (Real.log (N : ℝ)) *
        (1 + 6 / Real.log (N : ℝ)) by ring]
  have hlag_ub := lagarias_rhs_le_exp_gamma_mul_one_add hN100
  exact ⟨N, hMN, hlag_ub.trans_lt hsigma_gt⟩

/-- **Lagarias's theorem (2002)**: the Riemann Hypothesis is equivalent to
`σ(n) ≤ H_n + e^{H_n} log H_n` for all integers `n ≥ 1`. -/
theorem lagarias_iff_riemannHypothesis :
    (∀ n : ℕ, 1 ≤ n →
        ((σ 1 n : ℕ) : ℝ) ≤ (harmonic n : ℝ) + Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ)) ↔
      RiemannHypothesis := by
  refine ⟨fun hLag ↦ ?_, fun hRH _ hn ↦ lagarias_inequality_of_rh hRH hn⟩
  by_contra hNRH
  obtain ⟨n, hn, hgt⟩ := exists_lagarias_counterexample_of_not_rh hNRH 1
  exact not_le_of_gt hgt (hLag n hn)

/-- **Strict Lagarias equivalence**: the Riemann Hypothesis is equivalent to
`σ(n) < H_n + e^{H_n} log H_n` for all integers `n ≥ 2`. -/
theorem lagarias_strict_iff_riemannHypothesis :
    (∀ n : ℕ, 2 ≤ n →
        ((σ 1 n : ℕ) : ℝ) < (harmonic n : ℝ) + Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ)) ↔
      RiemannHypothesis := by
  refine ⟨fun hLag ↦ ?_, fun hRH _ hn ↦ lagarias_strict_of_rh hRH hn⟩
  by_contra hNRH
  obtain ⟨n, hn, hgt⟩ := exists_lagarias_counterexample_of_not_rh hNRH 2
  exact lt_asymm hgt (hLag n hn)

/-- **Direct Robin–Lagarias equivalence**: Robin's inequality (`n > 5040`) holds globally iff
Lagarias's inequality (`n ≥ 1`) holds globally. -/
theorem robin_iff_lagarias :
    (∀ n : ℕ, 5040 < n →
        ((σ 1 n : ℕ) : ℝ) < Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ))) ↔
      (∀ n : ℕ, 1 ≤ n →
        ((σ 1 n : ℕ) : ℝ) ≤ (harmonic n : ℝ) + Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ)) :=
  robin_iff_riemannHypothesis.trans lagarias_iff_riemannHypothesis.symm

end MathPapers.RobinLagariasDivisorBounds
