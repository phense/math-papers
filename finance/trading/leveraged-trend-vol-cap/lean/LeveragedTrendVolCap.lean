-- SPDX-License-Identifier: CC-BY-4.0
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

/-!
# Leveraged Trend + Volatility-Cap Strategy (`leveraged-trend-vol-cap`)

Machine-checked Lean 4 mathematical foundations for the Volatility-Capped Trend-Following
strategy (`F6` and conservative variant `F8`) applied to daily-reset `2x` (`LQQp_EQ`, UCITS
equity ETF) and `3x` (`QQQ3m_EQ`, collateralized ETP) Nasdaq-100 leveraged products.

The formalization establishes three groups of structural results without `sorry` and
using only standard Lean axioms:

1. **Daily-reset volatility decay (`2x`, `3x`, and inverse `-3x`):** exact round-trip
   path-dependence identities (`dailyResetTwoStep_eq`), strict dominance of unleveraged
   powers over `2x` and `3x` daily-reset products (`double_leverage_strictly_worse_than_squared`,
   `triple_leverage_strictly_worse_than_cubed`, `log_wealth_twoStep_lt_scaled`), exact
   factor-of-three drag ratio between `3x` and `2x` (`triple_drag_is_three_times_double`,
   `double_beats_triple_twoStep_shock`), and the exact factor-of-two quadratic drag penalty
   of inverse `-3x` over `+3x` (`inverse_triple_double_drag`,
   `positive_drift_favors_long_over_inverse`).
2. **F6 / F8 signal automaton and leverage exposure invariants:** bounded weights,
   conservative dominance `weightF8 ≤ weightF6`, monotonicity in realized volatility,
   the high-volatility cash circuit breaker (`high_vol_forces_cash`), the anti-falling-knife
   price filter (`earlyRecovery_anti_falling_knife`), standalone sleeve leverage bounds
   `[0, L]`, and optional 35/15/50 portfolio beta bounds (`portfolioBeta_bounds`).
3. **German after-tax compounding and `2x` UCITS ETF vs. `3x` ETP tax advantage:** exact
   closed-form tax-acceleration identity `τ(1 - τ) g₁ g₂` (`tax_acceleration_identity`,
   `tax_acceleration_strict`), the 30% Teilfreistellung advantage on single gains
   (`etp_tax_drag_exceeds_etf`), and strictly smaller tax-acceleration coefficient for
   2x UCITS equity ETFs (`18.4625%`) than for 3x ETPs (`26.375%`)
   (`etf_tax_accel_coeff_lt_etp`).
-/

public section

noncomputable section

namespace MathPapers.LeveragedTrendVolCap

/-! ## Section 1: Daily-Reset Volatility Decay (2x, 3x, and Inverse -3x) -/

/-- Two-day round-trip wealth factor of a daily-reset `L`-leveraged product under
symmetric opposing underlying daily returns `+r` and `-r`. -/
def dailyResetTwoStep (L r : ℝ) : ℝ :=
  (1 + L * r) * (1 - L * r)

/-- Closed-form round-trip wealth factor for symmetric shocks `+r, -r`. -/
theorem dailyResetTwoStep_eq (L r : ℝ) :
    dailyResetTwoStep L r = 1 - L ^ 2 * r ^ 2 := by
  unfold dailyResetTwoStep
  ring

/-- For any non-zero daily shock `r` with `r^2 < 1`, a 2x daily-reset product
strictly underperforms the square of the unleveraged two-day wealth `(1 - r^2)^2`. -/
theorem double_leverage_strictly_worse_than_squared (r : ℝ) (hr0 : r ≠ 0) (hr1 : r ^ 2 < 1) :
    dailyResetTwoStep 2 r < (1 - r ^ 2) ^ 2 := by
  rw [dailyResetTwoStep_eq]
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr0
  have hdiff : (1 - r ^ 2) ^ 2 - (1 - 2 ^ 2 * r ^ 2) = r ^ 2 * (2 + r ^ 2) := by
    ring
  have hfac : 0 < 2 + r ^ 2 := by linarith
  nlinarith

/-- For any non-zero daily shock `r`, the 2x daily-reset two-step wealth factor strictly
exceeds the 3x factor, with exact shock gap `5 r^2`. -/
theorem double_beats_triple_twoStep_shock (r : ℝ) (hr0 : r ≠ 0) :
    dailyResetTwoStep 3 r < dailyResetTwoStep 2 r := by
  rw [dailyResetTwoStep_eq, dailyResetTwoStep_eq]
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr0
  linarith

/-- For any non-zero daily shock `r` with `r^2 < 1/3`, a 3x daily-reset product
strictly underperforms the cube of the unleveraged two-day wealth `(1 - r^2)^3`. -/
theorem triple_leverage_strictly_worse_than_cubed (r : ℝ) (hr0 : r ≠ 0) (hr1 : r ^ 2 < 1 / 3) :
    dailyResetTwoStep 3 r < (1 - r ^ 2) ^ 3 := by
  rw [dailyResetTwoStep_eq]
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr0
  have hdiff : (1 - r ^ 2) ^ 3 - (1 - 3 ^ 2 * r ^ 2) = r ^ 2 * (6 + 3 * r ^ 2 - r ^ 4) := by
    ring
  have hfac : 0 < 6 + 3 * r ^ 2 - r ^ 4 := by
    have h1 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
    nlinarith
  nlinarith

/-- Logarithmic two-step volatility drag: for `0 < r^2 < 1/9`, the log wealth of
a 3x daily-reset ETF is strictly less than 3 times the log wealth of the underlying. -/
theorem log_wealth_twoStep_lt_scaled (r : ℝ) (hr0 : r ≠ 0) (hr1 : r ^ 2 < 1 / 9) :
    Real.log (dailyResetTwoStep 3 r) < 3 * Real.log (1 - r ^ 2) := by
  have hpos1 : 0 < dailyResetTwoStep 3 r := by
    rw [dailyResetTwoStep_eq]
    nlinarith
  have hpos_base : 0 < 1 - r ^ 2 := by
    have : 0 ≤ r ^ 2 := sq_nonneg r
    nlinarith
  have hlt : dailyResetTwoStep 3 r < (1 - r ^ 2) ^ 3 :=
    triple_leverage_strictly_worse_than_cubed r hr0 (by linarith)
  calc
    Real.log (dailyResetTwoStep 3 r) < Real.log ((1 - r ^ 2) ^ 3) :=
      Real.log_lt_log hpos1 hlt
    _ = 3 * Real.log (1 - r ^ 2) := by
      rw [Real.log_pow]
      norm_num

/-- Second-order Itô / Taylor relative quadratic volatility-drag coefficient
`L (L - 1) / 2` comparing daily-reset `L`-leveraged log-growth against `L` times
underlying log-growth. -/
def quadDragCoeff (L : ℝ) : ℝ :=
  L * (L - 1) / 2

theorem quadDragCoeff_double : quadDragCoeff 2 = 1 := by
  unfold quadDragCoeff
  norm_num

theorem quadDragCoeff_triple : quadDragCoeff 3 = 3 := by
  unfold quadDragCoeff
  norm_num

theorem quadDragCoeff_inverse_triple : quadDragCoeff (-3) = 6 := by
  unfold quadDragCoeff
  norm_num

/-- Exact factor-of-three penalty: a `+3x` daily-reset product suffers exactly three
times the relative quadratic volatility drag of a `+2x` product (`3σ^2` vs `1σ^2`). -/
theorem triple_drag_is_three_times_double :
    quadDragCoeff 3 = 3 * quadDragCoeff 2 := by
  rw [quadDragCoeff_triple, quadDragCoeff_double]
  norm_num

/-- Exact factor-of-two penalty: an inverse `-3x` daily-reset product suffers exactly
twice the relative quadratic volatility drag of a `+3x` long product (`6σ^2` vs `3σ^2`). -/
theorem inverse_triple_double_drag :
    quadDragCoeff (-3) = 2 * quadDragCoeff 3 := by
  rw [quadDragCoeff_triple, quadDragCoeff_inverse_triple]
  norm_num

/-- For every positive leverage `L > 0`, the inverse product `-L` incurs strictly larger
quadratic drag than the long product `+L`, with exact gap `L`. -/
theorem inverse_drag_gap (L : ℝ) :
    quadDragCoeff (-L) - quadDragCoeff L = L := by
  unfold quadDragCoeff
  ring

theorem inverse_always_exceeds_long_drag (L : ℝ) (hL : 0 < L) :
    quadDragCoeff L < quadDragCoeff (-L) := by
  linarith [inverse_drag_gap L]

/-- Under positive drift `μ > 0` and symmetric noise `±r`, the two-step wealth factor
of a `-L` inverse fund is strictly below that of a `+L` long fund. -/
theorem positive_drift_favors_long_over_inverse (L μ r : ℝ) (hL : 0 < L) (hμ : 0 < μ) :
    (1 - L * (μ + r)) * (1 - L * (μ - r)) < (1 + L * (μ + r)) * (1 + L * (μ - r)) := by
  have hdiff :
      (1 + L * (μ + r)) * (1 + L * (μ - r)) - (1 - L * (μ + r)) * (1 - L * (μ - r)) =
        4 * L * μ := by
    ring
  have hpos : 0 < 4 * L * μ := by positivity
  linarith

/-! ## Section 2: F6 / F8 Signal Automaton & Exposure Invariants -/

/-- Daily US-close market snapshot (`TQQQ` or `QLD` adjusted close and moving averages,
plus annualized 20-day realized volatility of `QQQ`). -/
structure MarketState where
  close : ℝ
  sma200 : ℝ
  sma50 : ℝ
  sma20 : ℝ
  vol20 : ℝ

/-- Condition 1 (Bull Core): leveraged close `> SMA-200` and `QQQ` 20-day annualized vol `< 35%`. -/
def bullCore (s : MarketState) : Prop :=
  s.sma200 < s.close ∧ s.vol20 < 35 / 100

/-- Condition 2 (Calm Early V-Recovery, Anti-Falling-Knife):
leveraged close `> SMA-50`, `> SMA-20`, and `QQQ` 20-day annualized vol `< 28%`. -/
def earlyRecovery (s : MarketState) : Prop :=
  s.sma50 < s.close ∧ s.sma20 < s.close ∧ s.vol20 < 28 / 100

/-- Solution A (`F6`) invested predicate for the leveraged trend sleeve. -/
def investedF6 (s : MarketState) : Prop :=
  bullCore s ∨ earlyRecovery s

/-- Sleeve allocation weight for Solution A (`F6`): `1` (100% leveraged ETF/ETP) or `0` (EUR cash). -/
def weightF6 (s : MarketState) : ℝ :=
  by classical exact if investedF6 s then 1 else 0

/-- Sleeve allocation weight for conservative variant `F8`: `1` in Bull Core, `1/2` in
early V-recovery while below `SMA-200`, and `0` in cash. -/
def weightF8 (s : MarketState) : ℝ :=
  by classical exact if bullCore s then 1 else if earlyRecovery s then 1 / 2 else 0

theorem weightF8_nonneg (s : MarketState) : 0 ≤ weightF8 s := by
  classical
  unfold weightF8
  split_ifs <;> norm_num

theorem weightF8_le_weightF6 (s : MarketState) : weightF8 s ≤ weightF6 s := by
  classical
  unfold weightF8 weightF6 investedF6
  by_cases hc : bullCore s
  · simp [hc]
  · by_cases he : earlyRecovery s
    · simp [hc, he]
      norm_num
    · simp [hc, he]

theorem weightF6_le_one (s : MarketState) : weightF6 s ≤ 1 := by
  classical
  unfold weightF6
  split_ifs <;> norm_num

theorem weightF6_nonneg (s : MarketState) : 0 ≤ weightF6 s :=
  le_trans (weightF8_nonneg s) (weightF8_le_weightF6 s)

/-- Monotonicity in realized volatility: lowering `vol20` with prices fixed preserves
both `bullCore` and `earlyRecovery`, hence preserves `investedF6`. -/
theorem investedF6_mono_vol (s : MarketState) {v' : ℝ} (hv : v' ≤ s.vol20)
    (h : investedF6 s) : investedF6 { s with vol20 := v' } := by
  rcases h with ⟨hc, hvol⟩ | ⟨h50, h20, hvol⟩
  · left
    exact ⟨hc, lt_of_le_of_lt hv hvol⟩
  · right
    exact ⟨h50, h20, lt_of_le_of_lt hv hvol⟩

/-- Volatility circuit breaker: whenever `QQQ` 20-day volatility reaches or exceeds `35%`,
both `F6` and `F8` force the leveraged sleeve into 100% EUR cash regardless of price. -/
theorem high_vol_forces_cash (s : MarketState) (hv : 35 / 100 ≤ s.vol20) :
    weightF6 s = 0 ∧ weightF8 s = 0 := by
  classical
  have hnc : ¬ bullCore s := by
    rintro ⟨_, hlt⟩
    linarith
  have hne : ¬ earlyRecovery s := by
    rintro ⟨_, _, hlt⟩
    linarith
  have hni : ¬ investedF6 s := by
    rintro (hc | he)
    · exact hnc hc
    · exact hne he
  unfold weightF6 weightF8
  simp [hni, hnc, hne]

/-- Anti-falling-knife invariant: an early V-recovery entry strictly requires price above
both `SMA-50` and `SMA-20` and volatility strictly below `28%`. -/
theorem earlyRecovery_anti_falling_knife (s : MarketState) (h : earlyRecovery s) :
    max s.sma50 s.sma20 < s.close ∧ s.vol20 < 28 / 100 := by
  rcases h with ⟨h50, h20, hv⟩
  exact ⟨max_lt h50 h20, hv⟩

/-- Standalone sleeve effective beta `L * wSleeve` is bounded in `[0, L]` for any `L ≥ 0`. -/
theorem sleeveBeta_bounds (L : ℝ) (hL : 0 ≤ L) (s : MarketState) :
    0 ≤ L * weightF6 s ∧ L * weightF6 s ≤ L := by
  have h0 := weightF6_nonneg s
  have h1 := weightF6_le_one s
  constructor
  · exact mul_nonneg hL h0
  · nlinarith

/-- Optional 35/15/50 core-satellite portfolio beta for a sleeve of leverage `L`
(`L = 2` gives `[0.35, 1.35]`, `L = 3` gives `[0.35, 1.85]`). -/
def portfolioBeta (L wSleeve : ℝ) : ℝ :=
  35 / 100 + L * (50 / 100) * wSleeve

theorem portfolioBeta_bounds (L : ℝ) (hL : 0 ≤ L) (s : MarketState) :
    35 / 100 ≤ portfolioBeta L (weightF6 s) ∧
      portfolioBeta L (weightF6 s) ≤ 35 / 100 + L / 2 := by
  have h0 := weightF6_nonneg s
  have h1 := weightF6_le_one s
  unfold portfolioBeta
  constructor <;> nlinarith

theorem portfolioBeta_cash_state (L : ℝ) (s : MarketState) (h : ¬ investedF6 s) :
    portfolioBeta L (weightF6 s) = 35 / 100 := by
  classical
  unfold portfolioBeta weightF6
  simp [h]

theorem portfolioBeta_f8_le_f6 (L : ℝ) (hL : 0 ≤ L) (s : MarketState) :
    portfolioBeta L (weightF8 s) ≤ portfolioBeta L (weightF6 s) := by
  unfold portfolioBeta
  nlinarith [weightF8_le_weightF6 s]

/-! ## Section 3: German After-Tax Compounding & 2x ETF vs. 3x ETP Tax Advantage -/

/-- German Abgeltungsteuer + Solidaritätszuschlag rate (`26.375%`, no church tax) for
collateralized `3x` ETPs (`QQQ3m_EQ`, 0% Teilfreistellung) and EUR cash interest. -/
def taxRateETP : ℝ := 26375 / 100000

/-- Effective German tax rate for UCITS equity ETFs with 30% Teilfreistellung (`18.4625%`),
applicable to both `1x` equity ETFs and `2x` leveraged UCITS equity ETFs (`LQQp_EQ`). -/
def taxRateEquityETF : ℝ := (70 / 100) * taxRateETP

theorem taxRateEquityETF_eq : taxRateEquityETF = 184625 / 1000000 := by
  unfold taxRateEquityETF taxRateETP
  norm_num

/-- Net wealth factor from a single taxable gain `g` at tax rate `τ`. -/
def afterTaxSingle (g τ : ℝ) : ℝ :=
  1 + g * (1 - τ)

/-- Net wealth factor when two consecutive gains `g1, g2` compound tax-deferred and are
taxed once at final liquidation. -/
def taxedOnce (g1 g2 τ : ℝ) : ℝ :=
  1 + ((1 + g1) * (1 + g2) - 1) * (1 - τ)

/-- Net wealth factor when gain `g1` is realized and taxed mid-horizon, and the after-tax
proceeds compound at `g2` and are taxed again at liquidation. -/
def taxedTwice (g1 g2 τ : ℝ) : ℝ :=
  afterTaxSingle g1 τ * afterTaxSingle g2 τ

/-- Exact German tax-acceleration identity: realizing an intermediate gain `g1` instead
of compounding tax-deferred permanently destroys `τ (1 - τ) g1 g2` of terminal net wealth. -/
theorem tax_acceleration_identity (g1 g2 τ : ℝ) :
    taxedOnce g1 g2 τ - taxedTwice g1 g2 τ = τ * (1 - τ) * g1 * g2 := by
  unfold taxedOnce taxedTwice afterTaxSingle
  ring

/-- Strict tax-acceleration penalty whenever `g1, g2 > 0` and `0 < τ < 1`. -/
theorem tax_acceleration_strict (g1 g2 τ : ℝ)
    (h1 : 0 < g1) (h2 : 0 < g2) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    taxedTwice g1 g2 τ < taxedOnce g1 g2 τ := by
  have hpos : 0 < τ * (1 - τ) * g1 * g2 := by
    have h1m : 0 < 1 - τ := by linarith
    positivity
  linarith [tax_acceleration_identity g1 g2 τ]

/-- On any positive gain `g > 0`, the 0% Teilfreistellung `3x` ETP tax rate (`26.375%`)
strictly underperforms the 30% Teilfreistellung `2x` UCITS ETF rate (`18.4625%`). -/
theorem etp_tax_drag_exceeds_etf (g : ℝ) (hg : 0 < g) :
    afterTaxSingle g taxRateETP < afterTaxSingle g taxRateEquityETF := by
  unfold afterTaxSingle taxRateEquityETF taxRateETP
  nlinarith

/-- Moreover, the quadratic tax-acceleration coefficient `τ(1 - τ)` is strictly smaller
for `2x` UCITS equity ETFs (`0.150539...`) than for `3x` ETPs (`0.194186...`), reducing
per-round-trip compounding friction by 22.5%. -/
theorem etf_tax_accel_coeff_lt_etp :
    taxRateEquityETF * (1 - taxRateEquityETF) < taxRateETP * (1 - taxRateETP) := by
  unfold taxRateEquityETF taxRateETP
  norm_num

end MathPapers.LeveragedTrendVolCap

end
