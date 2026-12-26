# Mega-Cap Regression-Channel Dislocations and Post-Regression Trailing Stops as a Core-Satellite Overlay

**Author:** Peter Hense<br>
**Date:** 2026-12-26<br>
**Lean 4 module:** `MathPapers.MegacapRegressionSatellite` (`finance/trading/megacap-regression-satellite/lean/MegacapRegressionSatellite.lean`, Lean `v4.36.0`)<br>
**Python reference:** `finance/trading/megacap-regression-satellite/python/strategy.py`<br>
**Status:** `CONDITIONAL / MANUAL ALERT OVERLAY` (read-only alert scanner; manual fundamental vetting required; not investment advice).

## Abstract

We study an alert for large US stocks that close at least three residual standard deviations below a rising regression line. A trailing stop activates on the first close at or above the current fitted line. Lean 4 verifies the least-squares equations, invariance under uniform rescaling, the stop transitions and a one-period allocation identity. In a historical simulation starting in June 2021, the ten-year channel with a 25% trailing stop returned 14.98% annually after modeled taxes, versus 12.80% for the S&P 500 proxy. Only eight positions entered the paired comparison ($t=1.41$), five still open at the endpoint. The sample cannot establish persistent excess returns.

**MSC 2020:** 91G10 (Primary), 62J05, 68V20 (Secondary)

**Keywords:** mega-cap equities, rolling linear regression, residual scores, trailing stops, core-satellite portfolios, Lean 4

---

## 1. Motivation and Research Evolution

A regression-channel alert selects recent losers within long rising trends. This raises a concern about momentum (Jegadeesh and Titman, 1993). A large negative residual can reflect lasting impairment. A return to the line can also result from the line falling.

We first compared exits on a broader universe with a USD 50 billion threshold, a four-standard-deviation entry rule and idle cash. From January 2016 to October 2026, selling at the fitted line produced 4.35% annual growth. A 25% trail active from entry produced 4.90%. Waiting for recovery before activating that trail produced 9.90%, or 10.39% with a 30% trail. These exploratory simulations motivated a separate test with an index core and a narrower universe.

---

## 2. Exact Strategy Specification

### 2.1 Universe and Rolling OLS Regression Channel
After each NYSE session, the scanner evaluates US equities satisfying market capitalization of at least USD 250 billion or rank 1–10 by capitalization within the screened universe. For a window of $N$ split-adjusted closing prices $y_0, \dots, y_{N-1}$ on the uniform grid $x_k = k \in \lbrace 0, \dots, N-1 \rbrace$ ($N = 2500$ for **Gold**, $N = 1250$ for **Silver**), define $\bar{x} = (N-1)/2$, $\bar{y} = \frac{1}{N}\sum_{k=0}^{N-1} y_k$, and:

$$
\hat{\beta} = \frac{\sum_{k=0}^{N-1} (k - \bar{x})(y_k - \bar{y})}{\sum_{k=0}^{N-1} (k - \bar{x})^2}, \qquad \hat{\alpha} = \bar{y} - \hat{\beta}\bar{x}, \qquad \hat{y}_k = \hat{\alpha} + \hat{\beta} k.
$$

The population residual standard deviation is $\sigma = \sqrt{\frac{1}{N}\sum_{k=0}^{N-1} (y_k - \hat{y}_k)^2}$ (`ddof = 0`) and the terminal score is $z = (y_{N-1} - \hat{y}_{N-1})/\sigma$ when $\sigma>0$. For a perfect fit set every score to zero, matching the reference implementation. A complete window ending today triggers an alert exactly when

$$
\hat{\beta} > 0 \quad \land \quad \hat{y}_{N-1} - 3\sigma > 0 \quad \land \quad z \le -3.0.
$$

### 2.2 Mandatory Fundamental Check and Two-Phase Exit Automaton
Gold has priority if both windows qualify. Silver denotes additional five-year alerts. Manual use requires a review of business impairment and solvency in recent filings. Section 4 evaluates the mechanical rules separately.

Write $\hat y_t$ for the endpoint of the newly fitted line on day $t$ using the original window length. While waiting, there is no stop. The first close $C_{t_0}\ge\hat y_{t_0}$ arms the trail with $M_{t_0}=C_{t_0}$. On subsequent closes update $M_t=\max(M_{t-1},C_t)$. A close at or below $S_t=(1-\delta)M_t$ signals a sale. The default is $\delta=0.25$. The trail remains active if the price later falls below the line. The formal state records the triggering close. The simulation normally sells at the following open.

![Illustrative stop trigger and conditional break-even threshold](figures/fig_channel_and_tsl.png)

*Figure 1. (a) Schematic path with a prescribed line and band. The closing price can cross below the stop. (b) The plotted bound uses the fitted line at activation. It bounds the trigger level from below, with no guarantee on execution.*

---

## 3. Formal Mathematical Model (Verified in Lean 4)

The following results group 23 public theorems in `MathPapers.MegacapRegressionSatellite` (`lean/MegacapRegressionSatellite.lean`, Lean `v4.36.0`) with zero `sorry` and standard axioms only.

### Theorem 3.1 (Rolling OLS Normal Equations and Global Optimality)
For any window length $N \ge 2$ and any price vector $y : \mathrm{Fin}(N) \to \mathbb{R}$:
1. **Centering and non-degeneracy:** $\sum_{k=0}^{N-1} (k - \bar{x}) = 0$ and $S_{xx}(N) = \sum_{k=0}^{N-1} (k - \bar{x})^2 > 0$.
2. **Normal equations:** $\sum_{k=0}^{N-1} e_k = 0$ and $\sum_{k=0}^{N-1} k e_k = 0$, where $e_k = y_k - \hat{y}_k$.
3. **Pythagorean SSR optimality:** For every alternative affine line $(a, b) \in \mathbb{R}^2$,

$$
\sum_{k=0}^{N-1} \bigl(y_k - (a + bk)\bigr)^2 = \sum_{k=0}^{N-1} e_k^2 + \sum_{k=0}^{N-1} \bigl(\hat{y}_k - (a + bk)\bigr)^2 \ge \sum_{k=0}^{N-1} e_k^2.
$$

Summing the grid gives $N(N-1)/2=N\bar x$. The grid contains two distinct points, so at least one centered square is positive. Since $e_k=(y_k-\bar y)-\hat\beta(k-\bar x)$, both $\sum_k e_k=0$ and $\sum_k(k-\bar x)e_k=S_{xy}-\hat\beta S_{xx}=0$, where $S_{xy}$ is the slope numerator. Adding $\bar x\sum_k e_k$ gives the second normal equation. Expanding the alternative squared errors leaves a cross term $2(\hat\alpha-a)\sum_k e_k+2(\hat\beta-b)\sum_k k e_k=0$. The remaining sum of squares is nonnegative.

(Lean: `sum_x_centered`, `Sxx_pos`, `sum_olsResid_eq_zero`, `sum_x_mul_olsResid_eq_zero`, `ols_pythagorean`, `ols_minimizes_ssr`.)

### Theorem 3.2 (Uniform Scale Invariance of the Channel Score)
For any positive rescaling factor $c > 0$ and every index $k \in \mathrm{Fin}(N)$, multiplying the entire price series by $c$ scales $\hat{\beta}$, $e_k$, and $\sigma$ linearly by $c$ and leaves the channel $z$-score strictly invariant:

$$
z(c \cdot y, k) = z(y, k).
$$

The slope numerator and mean scale by $c$, so each fitted value and residual scales by $c$. The residual variance scales by $c^2$, hence the standard deviation by $c$. The factor cancels for positive dispersion and a perfect fit remains perfect. This argument requires a single multiplier for the whole window. A split adjustment applied only to part of the window need not preserve the score.

Furthermore, the positive lower-band guard $\hat{y}_{N-1} - 3\sigma > 0$ with $\sigma \ge 0$ guarantees $\hat{y}_{N-1} > 0$.

(Lean: `olsSlope_scale`, `olsResid_scale`, `olsStd_scale`, `zScore_split_invariant`, `lower_band_guard_implies_pos_reg`.)

### Theorem 3.3 (Two-Phase Post-Regression TSL Invariants and Conditional Break-Even Bound)
For successive days that remain armed, the maximum update preserves the peak. Under the daily transition function `stepPos`:
1. **Waiting state.** From `waitingForReg`, no daily close price can transition directly to `sold`.
2. **Monotone peak and trigger.** On transitions that remain armed, $M_t \le M_{t+1}$ and for $\delta \le 1$, $(1-\delta) M_t \le (1-\delta) M_{t+1}$.
3. **Conditional gross break-even.** For $0\le\delta\le1$, if arming occurs at $M_{t_0} \ge \hat{y}_{t_0}$, the exit fills at or above the trigger ($P_{\mathrm{exit}} \ge (1-\delta) M_t$), and $P_{\mathrm{entry}} \le (1-\delta)\hat{y}_{t_0}$, then $P_{\mathrm{exit}} \ge P_{\mathrm{entry}}$. For the default $\delta = 1/4$:

$$
P_{\mathrm{entry}} \le \frac{3}{4} \hat{y}_{t_0} \iff \hat{y}_{t_0} \ge \frac{4}{3} P_{\mathrm{entry}} \quad (+33.33\%\text{ recovery to regression line}).
$$

A waiting position either stays in that state or arms the trail. Once armed, the maximum cannot decrease and multiplication by $1-\delta\ge0$ preserves order. Under the fill assumption,
$P_{\rm entry}\le(1-\delta)\hat y_{t_0}\le(1-\delta)M_t\le P_{\rm exit}$.
Dividing by $3/4$ gives the stated threshold. This is sufficient for gross break-even under the hypothesis. For example, an entry at 90 and activation at a fitted line and peak of 120 give a trigger of 90. A later close of 85 signals a sale below entry even before trading costs.

(Lean: `waiting_never_sells`, `tsl_peak_monotone`, `tsl_stop_monotone`, `locked_gain_after_recovery`, `locked_gain_threshold_25pct`.)

### Theorem 3.4 (Core-Satellite Paired-Alpha and Idle-Capital Dominance)
For a single common holding interval with fixed initial weight $\alpha\in[0,1]$, use simple returns on a common currency and cost basis. Let $R_{\mathrm{overlay}}(\alpha) = \alpha R_{\mathrm{sat}} + (1 - \alpha) R_{\mathrm{core}}$ and $R_{\mathrm{cashIdle}}(\alpha) = \alpha R_{\mathrm{sat}} + (1 - \alpha) R_{\mathrm{cash}}$. Then:
1. $R_{\mathrm{overlay}}(\alpha) - R_{\mathrm{core}} = \alpha(R_{\mathrm{sat}} - R_{\mathrm{core}})$, so for $\alpha > 0$, the overlay outperforms the core benchmark if and only if the satellite trades earn strictly positive **paired alpha** ($R_{\mathrm{sat}} > R_{\mathrm{core}}$).
2. For any idle fraction $1 - \alpha > 0$ and $R_{\mathrm{cash}} < R_{\mathrm{core}}$, deploying idle capital into the core index strictly dominates holding cash ($R_{\mathrm{cashIdle}}(\alpha) < R_{\mathrm{overlay}}(\alpha)$).

Subtracting the benchmark cancels the common core return. Subtracting the cash allocation instead gives $(1-\alpha)(R_{\rm core}-R_{\rm cash})$, positive under the stated assumptions. Neither identity equates a mean of overlapping trade returns with a difference in portfolio growth rates.

(Lean: `overlay_excess_over_core`, `overlay_beats_core_iff`, `overlay_dominates_cash_idle`.)

---

## 4. Empirical Audit Summary (2010–2026 Point-in-Time)

The archive contains 810 S&P 500 constituent series across 4,982 sessions from 2007-01-03 through 2026-10-21. Earlier prices extend the regression history for 500 series. Weekly membership snapshots use issuer identifiers where available. Capitalization ranks refer to covered constituents. Earlier coverage may omit failed or acquired firms. The later window includes 18 tracked delistings but cannot rule out all selection bias.

The ten-year Gold test assigns 10% per position unless marked 5%. Each five-year mega-cap row tests that window alone at 10% per position, including names that might also qualify for Gold. These rows do not measure incremental Silver signals or discretionary screening. The historical rule normally fills at the next open, can substitute closes for missing prices and excludes re-entry for 20 sessions after sale. Unused capital tracks SPY except in cash variants.

The EUR 100,000 simulations charge 0.20% per side for US stocks including conversion and 0.05% for ETF proxies. They model separate stock losses, 26.375% tax on stock gains and 18.4625% on qualifying equity funds. CAGR includes terminal liquidation. The reported Sharpe proxy is $(g-r_f)/v$, where $g$ is pre-liquidation CAGR, $r_f$ the annualized cash rate and $v$ annualized daily volatility. Maximum drawdown also uses the pre-liquidation path.

All windows end on 2026-10-21. They begin on 2010-01-04, 2016-01-04 and 2021-06-14. The last window was reused for comparisons. More than 80 configurations were explored (UNADJUSTED). Treat all results as descriptive (Bailey et al., 2017, Harvey and Liu, 2015).

For each position, subtract SPY's USD close-to-close return over the same dates from the stock's USD price return. The stock normally trades at opens, so the timestamps can differ. The paired column reports mean differences in percentage points before portfolio taxes, with $t=\bar d\sqrt{n}/s_d$ for sample standard deviation $s_d$ of the differences. Open positions enter at their final marks. Overlapping holdings violate the independence assumption behind a simple trade-level test.

EUR CAGR by start year. Sharpe proxy, maximum drawdown and paired statistics refer only to the window starting in June 2021.

| Portfolio | 2010 | 2016 | 2021 | Sh / DD | Paired pp (n, t) |
| --- | ---: | ---: | ---: | ---: | ---: |
| S&P 500 proxy | 14.53% | 13.07% | 12.80% | 0.88 / −24.0% | — |
| Nasdaq-100 proxy | 19.17% | 17.63% | 14.81% | 0.77 / −30.8% | — |
| Gold 10%, trail 25% | 14.96% | 13.93% | 14.98% | 0.95 / −26.1% | +25.2 (8, 1.41) |
| Gold 5%, trail 25% | 14.75% | 13.51% | 13.91% | 0.93 / −25.0% | +25.2 (8, 1.41) |
| 5y mega-cap, trail 25% | 13.43% | 13.43% | 14.92% | 0.93 / −26.7% | +17.2 (13, 1.01) |
| 5y mega-cap, trail 30% | 13.36% | 13.64% | 15.38% | 0.98 / −26.8% | +20.0 (13, 1.30) |
| 5y mid-cap, trail 25% | 12.11% | 10.56% | 11.16% | 0.80 / −21.9% | −21.7 (31, −2.30) |
| 50 slots, trail 35% | 12.64% | 10.02% | 7.53% | 0.54 / −21.1% | −17.0 (86, −2.58) |
| Exit at line, cash | 3.12% | 4.35% | 3.17% | 0.23 / −25.3% | −22.3 (20, −1.37) |

The mid-cap comparison uses USD 50–250 billion excluding the top ten, a four-standard-deviation threshold and 2% slots. Its full-sample mean difference was −20.7 points ($n=95$, $t=-3.16$). The 50-slot comparison uses a 750-day window, USD 20 billion floor and a solvency filter.

![Overlapping start dates and later-window comparisons](figures/fig_empirical_audit.png)

*Figure 2. (a) Each start runs through October 2026. Both standalone mega-cap screens use a 25% trail. (b) The June 2021 window includes both 25% and 30% five-year variants. Sh denotes the reported Sharpe proxy.*

---

## 5. Limitations, Lean 4 Formalization, and Axiom Audit

### Key Limitations
Gold beat SPY for all eight overlapping starts from 2016 to 2023. The full window contains ten positions (six open at the end, mean difference +21.0 points, $t=0.86$). The later window contains eight (five open, $t=1.41$). Neither sample establishes a durable advantage. The standalone five-year mega-cap test with a 25% trail beat SPY in all eight later starts and lagged it in all six starts from 2010 to 2015. The manual review step has no measured effect in these simulations. Before arming, a fully paid long position can lose its entire purchase price.

### Lean 4 Verification and Axiom Audit

Lean 4 (v4.36.0) built MegacapRegressionSatellite with warnings treated as errors and no proof placeholders. The axiom audit covers all 23 public theorems. Each uses only the standard axioms listed below. Run `lake env lean checks/Audit.lean` after the build to inspect each `#print axioms` result.

```text
[propext, Classical.choice, Quot.sound]
```

**AI-assistance disclosure.** Peter Hense is the sole author and takes responsibility for the manuscript. AI coding agents assisted with drafting, code, figures and formalization. The Lean 4 kernel (v4.36.0) independently checked the proofs. The axiom audit covers the formal results only. The Python reference implements the rules and does not reproduce the historical data or the simulations.

**License.** Peter Hense licenses this work under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).

## References
- Bailey, D. H., Borwein, J. M., López de Prado, M., and Zhu, Q. J. (2017). The Probability of Backtest Overfitting. *Journal of Computational Finance*, 20(4), 39–70. [DOI](https://doi.org/10.21314/JCF.2016.322)
- Harvey, C. R., and Liu, Y. (2015). Backtesting. *Journal of Portfolio Management*, 42(1), 13–28. [DOI](https://doi.org/10.3905/jpm.2015.42.1.013)
- Jegadeesh, N., and Titman, S. (1993). Returns to Buying Winners and Selling Losers: Implications for Stock Market Efficiency. *Journal of Finance*, 48(1), 65–91. [DOI](https://doi.org/10.1111/j.1540-6261.1993.tb04702.x)
