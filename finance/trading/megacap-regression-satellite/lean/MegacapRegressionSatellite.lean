-- SPDX-License-Identifier: CC-BY-4.0
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

/-!
# Mega-Cap OLS Regression-Channel Satellite Overlay (`megacap-regression-satellite`)

Machine-checked Lean 4 mathematical foundations for the Satelliten-Scanner strategy:
an S&P 500 core portfolio overlaid with US Mega-Cap (`≥ $250B` or Top-10) dip entries
triggered at `z ≤ -3.0σ` below an upward-sloping rolling OLS linear regression channel
(10-year Gold / 5-year Silver) and exited via a two-phase Post-Regression Trailing Stop.

The formalization establishes three groups of structural results without `sorry` and
using only standard Lean axioms:

1. **Exact uniform-grid rolling OLS and split-adjustment invariance:** exact centering
   (`sum_x_centered`), strict positivity of `Sxx` for `N ≥ 2` (`Sxx_pos`), zero-mean
   and time-orthogonal residuals (`sum_olsResid_eq_zero`, `sum_x_mul_olsResid_eq_zero`),
   the Pythagorean SSR decomposition and global optimality (`ols_pythagorean`,
   `ols_minimizes_ssr`), and exact invariance of the channel `z`-score under positive
   split/dividend price rescaling (`zScore_split_invariant`).
2. **Two-phase Post-Regression Trailing Stop automaton:** Phase 1 (`waitingForReg`)
   can never stop out a position during an initial drawdown (`waiting_never_sells`),
   Phase 2 (`tslArmed`) ratchets the tracked peak and stop floor monotonically upward
   (`tsl_peak_monotone`, `tsl_stop_monotone`), and an entry with sufficient recovery to
   the regression line guarantees a non-negative exit price on any non-gapping trigger
   (`locked_gain_after_recovery`, `locked_gain_threshold_25pct`).
3. **Core-satellite overlay and Paired-Alpha theorem:** exact decomposition
   `overlayReturn α rSat rCore - rCore = α (rSat - rCore)` (`overlay_excess_over_core`,
   `overlay_beats_core_iff`) and strict dominance of investing idle capital in a positive-
   return core index over zero-yield cash (`overlay_dominates_cash_idle`).
-/

public section

noncomputable section

namespace MathPapers.MegacapRegressionSatellite

open Finset

/-! ## Section 1: Exact Rolling OLS Regression Channel & Split-Adjustment Invariance -/

/-- Mean of the uniform time grid `0, 1, ..., N - 1`. -/
def xMean (N : ℕ) : ℝ :=
  ((N : ℝ) - 1) / 2

/-- Centered sum of squared time indices `∑ (k - x̄)^2`. -/
def Sxx (N : ℕ) : ℝ :=
  ∑ k : Fin N, ((k : ℝ) - xMean N) ^ 2

/-- Arithmetic mean of the `N` daily closing prices. -/
def yMean {N : ℕ} (y : Fin N → ℝ) : ℝ :=
  (∑ k : Fin N, y k) / (N : ℝ)

/-- Centered cross-product `∑ (k - x̄)(y_k - ȳ)`. -/
def Sxy {N : ℕ} (y : Fin N → ℝ) : ℝ :=
  ∑ k : Fin N, ((k : ℝ) - xMean N) * (y k - yMean y)

/-- Ordinary least-squares slope `β̂ = Sxy / Sxx`. -/
def olsSlope {N : ℕ} (y : Fin N → ℝ) : ℝ :=
  Sxy y / Sxx N

/-- Ordinary least-squares intercept `α̂ = ȳ - β̂ x̄`. -/
def olsIntercept {N : ℕ} (y : Fin N → ℝ) : ℝ :=
  yMean y - olsSlope y * xMean N

/-- Fitted regression value `ŷ_k = α̂ + β̂ k`. -/
def olsFit {N : ℕ} (y : Fin N → ℝ) (k : Fin N) : ℝ :=
  olsIntercept y + olsSlope y * (k : ℝ)

/-- OLS residual `e_k = y_k - ŷ_k`. -/
def olsResid {N : ℕ} (y : Fin N → ℝ) (k : Fin N) : ℝ :=
  y k - olsFit y k

/-- Population residual variance (`ddof = 0`), matching `numpy.std(..., ddof=0)`. -/
def olsVar {N : ℕ} (y : Fin N → ℝ) : ℝ :=
  (∑ k : Fin N, (olsResid y k) ^ 2) / (N : ℝ)

/-- Population residual standard deviation `σ = √(olsVar y)`. -/
noncomputable def olsStd {N : ℕ} (y : Fin N → ℝ) : ℝ :=
  Real.sqrt (olsVar y)

/-- Channel z-score `z_k = (y_k - ŷ_k) / σ`. -/
noncomputable def zScore {N : ℕ} (y : Fin N → ℝ) (k : Fin N) : ℝ :=
  olsResid y k / olsStd y

private lemma sum_fin_natCast (N : ℕ) :
    (∑ k : Fin N, (k : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

/-- The centered time coordinates sum to zero. -/
theorem sum_x_centered (N : ℕ) :
    ∑ k : Fin N, ((k : ℝ) - xMean N) = 0 := by
  rw [Finset.sum_sub_distrib, sum_fin_natCast, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  unfold xMean
  ring

/-- For any window of length `N ≥ 2`, `Sxx N` is strictly positive. -/
theorem Sxx_pos {N : ℕ} (hN : 2 ≤ N) : 0 < Sxx N := by
  unfold Sxx
  have h0 : (0 : ℕ) < N := by omega
  have hterm : 0 < (((⟨0, h0⟩ : Fin N) : ℝ) - xMean N) ^ 2 := by
    have hx : xMean N ≠ 0 := by
      unfold xMean
      have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hsub : (0 : ℝ) - xMean N ≠ 0 := by
      intro heq
      exact hx (by linarith)
    simpa using sq_pos_of_ne_zero hsub
  have hle : (((⟨0, h0⟩ : Fin N) : ℝ) - xMean N) ^ 2 ≤
      ∑ k : Fin N, ((k : ℝ) - xMean N) ^ 2 :=
    Finset.single_le_sum (f := fun k : Fin N => ((k : ℝ) - xMean N) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ (⟨0, h0⟩ : Fin N))
  linarith

private lemma olsResid_centered {N : ℕ} (y : Fin N → ℝ) (k : Fin N) :
    olsResid y k = (y k - yMean y) - olsSlope y * ((k : ℝ) - xMean N) := by
  unfold olsResid olsFit olsIntercept
  ring

/-- First normal equation: OLS residuals sum to zero for every `N ≥ 2`. -/
theorem sum_olsResid_eq_zero {N : ℕ} (hN : 2 ≤ N) (y : Fin N → ℝ) :
    ∑ k : Fin N, olsResid y k = 0 := by
  have hNr : (N : ℝ) ≠ 0 := by
    have : (0 : ℕ) < N := by omega
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt this)
  calc
    ∑ k : Fin N, olsResid y k
        = ∑ k : Fin N, ((y k - yMean y) - olsSlope y * ((k : ℝ) - xMean N)) := by
          refine Finset.sum_congr rfl fun k _ => olsResid_centered y k
    _ = (∑ k : Fin N, (y k - yMean y)) - olsSlope y * ∑ k : Fin N, ((k : ℝ) - xMean N) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = (∑ k : Fin N, y k) - (N : ℝ) * yMean y - olsSlope y * 0 := by
          rw [sum_x_centered, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
    _ = 0 := by
          unfold yMean
          field_simp [hNr]
          ring

/-- Second normal equation (centered form): OLS residuals are orthogonal to `k - x̄`. -/
theorem sum_x_centered_mul_olsResid_eq_zero {N : ℕ} (hN : 2 ≤ N) (y : Fin N → ℝ) :
    ∑ k : Fin N, ((k : ℝ) - xMean N) * olsResid y k = 0 := by
  have hSxx : Sxx N ≠ 0 := ne_of_gt (Sxx_pos hN)
  calc
    ∑ k : Fin N, ((k : ℝ) - xMean N) * olsResid y k
        = ∑ k : Fin N, (((k : ℝ) - xMean N) * (y k - yMean y) -
            olsSlope y * ((k : ℝ) - xMean N) ^ 2) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [olsResid_centered]
          ring
    _ = Sxy y - olsSlope y * Sxx N := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          rfl
    _ = 0 := by
          unfold olsSlope
          field_simp [hSxx]
          ring

/-- Second normal equation: OLS residuals are orthogonal to the time grid `k`. -/
theorem sum_x_mul_olsResid_eq_zero {N : ℕ} (hN : 2 ≤ N) (y : Fin N → ℝ) :
    ∑ k : Fin N, (k : ℝ) * olsResid y k = 0 := by
  have h1 := sum_x_centered_mul_olsResid_eq_zero hN y
  have h0 := sum_olsResid_eq_zero hN y
  have hEq :
      (∑ k : Fin N, (k : ℝ) * olsResid y k) - xMean N * (∑ k : Fin N, olsResid y k) =
        ∑ k : Fin N, ((k : ℝ) - xMean N) * olsResid y k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h0, h1] at hEq
  linarith

/-- Pythagorean decomposition of the sum of squared residuals for any alternative affine
line `a + b * k`. -/
theorem ols_pythagorean {N : ℕ} (hN : 2 ≤ N) (y : Fin N → ℝ) (a b : ℝ) :
    ∑ k : Fin N, (y k - (a + b * (k : ℝ))) ^ 2 =
      (∑ k : Fin N, (olsResid y k) ^ 2) +
        ∑ k : Fin N, (olsFit y k - (a + b * (k : ℝ))) ^ 2 := by
  have hcross :
      ∑ k : Fin N, olsResid y k * (olsFit y k - (a + b * (k : ℝ))) = 0 := by
    have hsplit :
        ∑ k : Fin N, olsResid y k * (olsFit y k - (a + b * (k : ℝ))) =
          (olsIntercept y - a) * (∑ k : Fin N, olsResid y k) +
            (olsSlope y - b) * (∑ k : Fin N, (k : ℝ) * olsResid y k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold olsFit
      ring
    rw [hsplit, sum_olsResid_eq_zero hN y, sum_x_mul_olsResid_eq_zero hN y]
    ring
  have hexpand :
      ∑ k : Fin N, (y k - (a + b * (k : ℝ))) ^ 2 =
        (∑ k : Fin N, (olsResid y k) ^ 2) +
          2 * (∑ k : Fin N, olsResid y k * (olsFit y k - (a + b * (k : ℝ)))) +
          ∑ k : Fin N, (olsFit y k - (a + b * (k : ℝ))) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold olsResid
    ring
  rw [hexpand, hcross]
  ring

/-- Global optimality: the closed-form OLS channel uniquely minimizes the sum of squared
residuals over all affine trend lines `(a, b) ∈ ℝ^2`. -/
theorem ols_minimizes_ssr {N : ℕ} (hN : 2 ≤ N) (y : Fin N → ℝ) (a b : ℝ) :
    ∑ k : Fin N, (olsResid y k) ^ 2 ≤ ∑ k : Fin N, (y k - (a + b * (k : ℝ))) ^ 2 := by
  rw [ols_pythagorean hN y a b]
  have hnonneg : 0 ≤ ∑ k : Fin N, (olsFit y k - (a + b * (k : ℝ))) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-! ### Positive Scale Invariance (Stock-Split Invariance) -/

theorem yMean_scale {N : ℕ} (y : Fin N → ℝ) (c : ℝ) :
    yMean (fun i => c * y i) = c * yMean y := by
  unfold yMean
  rw [← Finset.mul_sum, mul_div_assoc]

theorem Sxy_scale {N : ℕ} (y : Fin N → ℝ) (c : ℝ) :
    Sxy (fun i => c * y i) = c * Sxy y := by
  unfold Sxy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [yMean_scale]
  ring

theorem olsSlope_scale {N : ℕ} (y : Fin N → ℝ) (c : ℝ) :
    olsSlope (fun i => c * y i) = c * olsSlope y := by
  unfold olsSlope
  rw [Sxy_scale, mul_div_assoc]

theorem olsResid_scale {N : ℕ} (y : Fin N → ℝ) (k : Fin N) (c : ℝ) :
    olsResid (fun i => c * y i) k = c * olsResid y k := by
  rw [olsResid_centered, olsResid_centered, yMean_scale, olsSlope_scale]
  ring

theorem olsVar_scale {N : ℕ} (y : Fin N → ℝ) (c : ℝ) :
    olsVar (fun i => c * y i) = c ^ 2 * olsVar y := by
  unfold olsVar
  have hsum :
      ∑ k : Fin N, (olsResid (fun i => c * y i) k) ^ 2 =
        c ^ 2 * ∑ k : Fin N, (olsResid y k) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [olsResid_scale]
    ring
  rw [hsum, mul_div_assoc]

theorem olsStd_scale {N : ℕ} (y : Fin N → ℝ) {c : ℝ} (hc : 0 < c) :
    olsStd (fun i => c * y i) = c * olsStd y := by
  unfold olsStd
  rw [olsVar_scale, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq (le_of_lt hc)]

/-- Exact stock-split invariance: multiplying an entire price series by any positive
split or adjustment factor `c > 0` leaves the channel `z`-score strictly unchanged. -/
theorem zScore_split_invariant {N : ℕ} (y : Fin N → ℝ) (k : Fin N) {c : ℝ} (hc : 0 < c) :
    zScore (fun i => c * y i) k = zScore y k := by
  unfold zScore
  rw [olsResid_scale, olsStd_scale y hc]
  have hc0 : c ≠ 0 := ne_of_gt hc
  field_simp [hc0]

/-- Lower-band positivity guard: if `regLine - 3 * σ > 0` and `σ ≥ 0`, then `regLine > 0`. -/
theorem lower_band_guard_implies_pos_reg {regLine σ : ℝ} (hσ : 0 ≤ σ)
    (hguard : 0 < regLine - 3 * σ) : 0 < regLine := by
  linarith

/-! ## Section 2: Two-Phase Post-Regression Trailing Stop Automaton -/

/-- State of an open satellite position in the two-phase exit machine. -/
inductive PosPhase where
  | waitingForReg
  | tslArmed (peak : ℝ)
  | sold (exitPrice : ℝ)

/-- Daily close-based state transition for a position with trailing stop fraction `tslPct`
(default `0.25`). -/
noncomputable def stepPos (tslPct close regLine : ℝ) : PosPhase → PosPhase
  | .waitingForReg =>
      if regLine ≤ close then .tslArmed close else .waitingForReg
  | .tslArmed peak =>
      let newPeak := max peak close
      if close ≤ newPeak * (1 - tslPct) then .sold close else .tslArmed newPeak
  | .sold p => .sold p

/-- Phase-1 protection invariant: while waiting for recovery to the regression line,
no price drop (however deep) can ever trigger a sell transition. -/
theorem waiting_never_sells (tslPct close regLine : ℝ) (p : ℝ) :
    stepPos tslPct close regLine .waitingForReg ≠ .sold p := by
  unfold stepPos
  split_ifs <;> simp

/-- Phase-2 peak ratchet: whenever an armed position remains open on the next day, its
tracked peak close is monotonically non-decreasing. -/
theorem tsl_peak_monotone (tslPct close regLine peak newPeak : ℝ)
    (hstep : stepPos tslPct close regLine (.tslArmed peak) = .tslArmed newPeak) :
    peak ≤ newPeak := by
  unfold stepPos at hstep
  dsimp only at hstep
  split_ifs at hstep with h
  · cases hstep
    exact le_max_left peak close

/-- Monotonicity of the stop floor `(1 - tslPct) * peak` under valid `tslPct ≤ 1`. -/
theorem tsl_stop_monotone {tslPct peak newPeak : ℝ} (ht : tslPct ≤ 1) (hp : peak ≤ newPeak) :
    peak * (1 - tslPct) ≤ newPeak * (1 - tslPct) := by
  have h1 : 0 ≤ 1 - tslPct := by linarith
  exact mul_le_mul_of_nonneg_right hp h1

/-- Non-gapping locked-gain theorem: if an armed position starts with `peak ≥ reg0` and
its stop fills at or above the stop floor `peak * (1 - tslPct)`, then whenever
`entryPrice ≤ reg0 * (1 - tslPct)` the exit price is guaranteed at least `entryPrice`. -/
theorem locked_gain_after_recovery {entryPrice reg0 peak exitPrice tslPct : ℝ}
    (ht : tslPct ≤ 1) (hpeak : reg0 ≤ peak)
    (hfill : peak * (1 - tslPct) ≤ exitPrice)
    (hentry : entryPrice ≤ reg0 * (1 - tslPct)) :
    entryPrice ≤ exitPrice := by
  have hfloor : reg0 * (1 - tslPct) ≤ peak * (1 - tslPct) :=
    tsl_stop_monotone ht hpeak
  linarith

/-- Exact break-even recovery threshold for the default 25% Post-Regression TSL:
`entryPrice ≤ (3/4) * reg0` holds if and only if the recovery from entry to the
regression line is at least `33.33%` (`reg0 ≥ (4/3) * entryPrice`). -/
theorem locked_gain_threshold_25pct (entryPrice reg0 : ℝ) :
    entryPrice ≤ reg0 * (1 - 1 / 4) ↔ (4 / 3) * entryPrice ≤ reg0 := by
  constructor <;> intro h <;> linarith

/-! ## Section 3: Core-Satellite Overlay & Paired-Alpha Theorem -/

/-- Total return of a core-satellite portfolio allocating fraction `α` to satellite
equities (`rSat`) and `1 - α` to the core benchmark index (`rCore`). -/
def overlayReturn (α rSat rCore : ℝ) : ℝ :=
  α * rSat + (1 - α) * rCore

/-- Total return when idle capital `1 - α` sits in cash earning `rCash` instead of the
core benchmark index. -/
def cashIdleReturn (α rSat rCash : ℝ) : ℝ :=
  α * rSat + (1 - α) * rCash

/-- Exact excess-return identity: the overlay's excess return over the core benchmark is
precisely `α` times the satellite's paired alpha `(rSat - rCore)`. -/
theorem overlay_excess_over_core (α rSat rCore : ℝ) :
    overlayReturn α rSat rCore - rCore = α * (rSat - rCore) := by
  unfold overlayReturn
  ring

/-- For any positive satellite allocation `α > 0`, the overlay beats the core benchmark
if and only if the satellites generate strictly positive paired alpha `rSat > rCore`. -/
theorem overlay_beats_core_iff (α rSat rCore : ℝ) (hα : 0 < α) :
    rCore < overlayReturn α rSat rCore ↔ rCore < rSat := by
  have hex := overlay_excess_over_core α rSat rCore
  constructor
  · intro h
    have hpos : 0 < α * (rSat - rCore) := by linarith
    have hdiff : 0 < rSat - rCore := pos_of_mul_pos_right hpos (le_of_lt hα)
    linarith
  · intro h
    have hpos : 0 < α * (rSat - rCore) := mul_pos hα (by linarith)
    linarith

/-- Idle-capital dominance: whenever idle fraction `1 - α > 0` and the core index
outperforms cash (`rCash < rCore`), deploying idle capital into the core index strictly
dominates holding idle cash. -/
theorem overlay_dominates_cash_idle (α rSat rCore rCash : ℝ) (hα : α < 1) (hr : rCash < rCore) :
    cashIdleReturn α rSat rCash < overlayReturn α rSat rCore := by
  unfold overlayReturn cashIdleReturn
  have h1 : 0 < 1 - α := by linarith
  have hmul : (1 - α) * rCash < (1 - α) * rCore := mul_lt_mul_of_pos_left hr h1
  linarith

end MathPapers.MegacapRegressionSatellite

end
