# Volatility-Capped Trend Following on 2x and 3x Daily-Reset Nasdaq-100 Products under German Retail Taxation

**Author:** Peter Hense<br>
**Date:** 2026-12-26<br>
**Lean 4 module:** `MathPapers.LeveragedTrendVolCap` (`finance/trading/leveraged-trend-vol-cap/lean/LeveragedTrendVolCap.lean`, Lean `v4.36.0`)<br>
**Python reference:** `finance/trading/leveraged-trend-vol-cap/python/strategy.py`<br>
**Status:** `CONDITIONAL / RESEARCH-ONLY` (manual research reference; automated execution retired; not investment advice).

## Abstract

We apply the same daily trend rule to European Nasdaq-100 products with 2× and 3× leverage. Each variant uses its own US trend series and the same volatility filter. In the 2016–2026 simulation with next-open fills, the 3× variant had higher compound annual growth (34.64% versus 29.06%), while the 2× variant had a smaller maximum drawdown (31.8% versus 42.3%). These estimates depend on execution and simplified German tax assumptions. Leverage, signal series and tax treatment change together. In a separate US simulation with the same 2× leverage model, F6 on the Nasdaq-100 returned 26.62% per year versus 9.07% for rotation among three sectors. In a separate Amundi test, a 0.5% exit buffer reduced exits from 29 to 26 but increased maximum drawdown. Lean 4 verifies the two-step wealth identities, quadratic coefficients, allocation bounds and a two-gain tax identity. The comparison is exploratory.

**MSC 2020:** 91G10 (Primary), 91G70, 68V20 (Secondary)

**Keywords:** Nasdaq-100, leveraged ETFs, daily reset, trend following, realized volatility, tax deferral, sector rotation, Lean 4

---

## 1. Introduction and Economic Mechanism

A moving average measures trend (Faber, 2007). A volatility filter limits exposure in turbulent periods (Moreira and Muir, 2017). Here the product resets its leverage daily, so the sequence of returns matters (Avellaneda and Zhang, 2010). For fixed leverage $L$ and a small daily index return $r$, Taylor expansion at zero gives
$$
\log(1+Lr)-L\log(1+r)=-q(L)r^2+O(|r|^3),\qquad q(L)=L(L-1)/2.
$$
The linear terms cancel and the quadratic terms are $-L^2r^2/2$ and $Lr^2/2$. This comparison assumes positive wealth factors and ignores fees and financing. The coefficients are exact. Replacing summed squared returns by annualized variance gives an approximation to relative log growth. It does not predict a fixed annual loss. Section 3 separates the algebra checked in Lean from this interpretation.

We compare standalone sleeves. A sleeve switches between the leveraged product and cash. Section 4 also reports an optional annually rebalanced portfolio.

---

## 2. Strategy Specification and EUR Instruments

### 2.1 EUR Instruments (EUR account, assumed zero conversion cost)

| Variant | Leverage | Instrument | ISIN | Venue & T212 ID | US Signal Pair | Model tax rate |
|---|---:|---|---|---|---|---|
| **2× Nasdaq-100** | $+2\times$ | Amundi Nasdaq-100 Daily (2x) Leveraged UCITS ETF (Acc) | `FR0010342592` | Euronext Paris EUR (`LQQp_EQ`) | `QLD` + `QQQ` | **18.4625%** (30% TFS) |
| **3× Nasdaq-100** | $+3\times$ | WisdomTree NASDAQ 100 3x Daily Leveraged | `IE00BLRPRL42` | Borsa Italiana EUR (`QQQ3m_EQ`) | `TQQQ` + `QQQ` | **26.375%** (0% TFS) |
| Cash State | $0\times$ | EUR cash or `XEON` | — / `LU0290358497` | EUR Cash / Xetra (`DBXTd_EQ`) | — | 26.375% |

We model a German private account without church tax or allowances. The base rate is 25% plus a 5.5% surcharge on that tax, or 26.375%. For a qualifying equity fund the model taxes 70% of the gain, giving 18.4625%. Amundi classified FR0010342592 as an equity fund in its April 2026 factsheet. We model the WisdomTree debt security without the exemption. The distinction depends on product classification, not the leverage multiple. These fixed rates are scenarios applied across the sample, including earlier tax regimes.

[Amundi factsheet, 2026-04-30](https://www.amundietf.de/pdfDocuments/monthly-factsheet/FR0010342592/DEU/DEU/INSTITUTIONNEL/ETF) · [WisdomTree product terms](https://www.wisdomtree.eu/de-de/etps/equities/wisdomtree-nasdaq-100-3x-daily-leveraged) · [InvStG, section 2(6)](https://www.gesetze-im-internet.de/invstg_2018/__2.html) · [InvStG, section 20(1)](https://www.gesetze-im-internet.de/invstg_2018/__20.html)

### 2.2 Signal Definition (Solution A / `F6` and Conservative Variant `F8`)

After each US session, use adjusted USD closes. Let $C_t$ denote QLD for 2× and TQQQ for 3×. Each simple moving average ends at $t$ and includes the current close. Compute $\sigma_{20}$ from the last 20 simple QQQ returns (21 closes) using the sample standard deviation multiplied by $\sqrt{252}$. The exchange calendar determines the close, including shortened sessions.

Under `F6`, the sleeve is 100% invested in the leveraged product ($w_{\mathrm{F6}} = 1$) if and only if:

$$
\bigl(C_t > \mathrm{SMA}_{200} \land \sigma_{20} < 0.35\bigr) \lor \bigl(C_t > \mathrm{SMA}_{50} \land C_t > \mathrm{SMA}_{20} \land \sigma_{20} < 0.28\bigr).
$$

Otherwise F6 holds EUR cash. F8 assigns weight 1 if the first clause holds, 1/2 if only the second holds (including equality with the 200-day average), and zero otherwise. The primary tests use unbuffered F6. Section 4.6 examines the exit buffer used by the Amundi indicator. A discretionary limit order during the next US–European overlap may fill at a different price or remain unfilled.

![Quadratic term and mutually exclusive signal states](figures/fig_vol_decay_and_signal.png)

*Figure 1. (a) The annualized quadratic term in the small-return approximation, using QQQ volatility as a proxy. (b) Target weights by price state. At a cutoff the corresponding strict volatility test fails.*

---

## 3. Formal Mathematical Model (Verified in Lean 4)

The following results group 29 public theorems in `MathPapers.LeveragedTrendVolCap` (`lean/LeveragedTrendVolCap.lean`, Lean `v4.36.0`) with zero `sorry` and standard axioms only.

### Theorem 3.1 (Two-Step Daily-Reset Path Dependence: `2x` vs. `3x`)
For any leverage $L \in \mathbb{R}$ and opposing daily returns $+r, -r$, $\mathrm{dailyResetTwoStep}(L, r) = (1 + Lr)(1 - Lr) = 1 - L^2 r^2$. For every $r \ne 0$:

1. If $r^2 < 1$, then $(1 + 2r)(1 - 2r) < (1 - r^2)^2$ (exact gap $r^2(2 + r^2) > 0$).
2. $(1 + 3r)(1 - 3r) < (1 + 2r)(1 - 2r)$ (exact shock gap $5 r^2 > 0$).
3. If $r^2 < 1/3$, then $(1 + 3r)(1 - 3r) < (1 - r^2)^3$ (exact gap $r^2(6 + 3r^2 - r^4) > 0$), and for $r^2 < 1/9$, $\log((1+3r)(1-3r)) < 3\log(1 - r^2)$.

Expanding the squares and cube gives the stated gaps. For the logarithmic comparison both factors are positive when $r^2<1/9$, so the strict inequality survives taking logs. Outside the positive-factor domain the formulas are polynomial comparisons only.

(Lean: `dailyResetTwoStep_eq`, `double_leverage_strictly_worse_than_squared`, `double_beats_triple_twoStep_shock`, `triple_leverage_strictly_worse_than_cubed`, `log_wealth_twoStep_lt_scaled`.)

### Theorem 3.2 (Exact `2x` / `3x` / `-3x` Quadratic Volatility-Drag Hierarchy)
Define the quadratic relative drag coefficient $q(L) = L(L - 1)/2$. Then:

$$
q(2) = 1, \qquad q(3) = 3 = 3 q(2), \qquad q(-3) = 6 = 2 q(3),
$$

and for every $L > 0$, $q(-L) - q(L) = L > 0$. These coefficient identities follow by substitution. Moreover, for $L>0$, under any positive drift $\mu > 0$ and symmetric noise $\pm r$, $(1 - L(\mu+r))(1 - L(\mu-r)) < (1 + L(\mu+r))(1 + L(\mu-r))$ with exact gap $4L\mu > 0$ by expansion.

(Lean: `quadDragCoeff_double`, `triple_drag_is_three_times_double`, `inverse_triple_double_drag`, `inverse_always_exceeds_long_drag`, `positive_drift_favors_long_over_inverse`.)

### Theorem 3.3 (Signal Monotonicity, Circuit Breaker, and Exposure Bounds)
For every market snapshot $s$ and leverage $L \ge 0$:
1. $0 \le w_{\mathrm{F8}}(s) \le w_{\mathrm{F6}}(s) \le 1$, and target exposure satisfies $0 \le L w_{\mathrm{F6}}(s) \le L$.
2. Lowering $\sigma_{20}$ with prices fixed preserves `investedF6`; whenever $\sigma_{20} \ge 0.35$, both $w_{\mathrm{F6}}(s) = 0$ and $w_{\mathrm{F8}}(s) = 0$.
3. `earlyRecovery(s)` implies $\max(\mathrm{SMA}_{50}, \mathrm{SMA}_{20}) < C$ and $\sigma_{20} < 0.28$.
4. At the target weights of an optional 35/15/50 portfolio ($\beta(L, w) = 0.35 + 0.50 L w$), $\beta(L, w_{\mathrm{F6}}(s)) \in [0.35, 0.35 + L/2]$ (`[0.35, 1.35]` for $L=2$; `[0.35, 1.85]` for $L=3$) and collapses to $0.35$ in cash state.

For F6 investment, lowering volatility at fixed prices preserves the satisfied clause. The possible weight pairs (F6, F8) are $(0,0)$, $(1,1/2)$ and $(1,1)$. Substitution gives the bounds. These target exposures assume unit core exposure and can drift between rebalances.

(Lean: `weightF8_le_weightF6`, `investedF6_mono_vol`, `high_vol_forces_cash`, `earlyRecovery_anti_falling_knife`, `sleeveBeta_bounds`, `portfolioBeta_bounds`, `portfolioBeta_cash_state`.)

### Theorem 3.4 (Tax Deferral for Two Gains)
Let $g_1,g_2>0$ be consecutive gains and $0<\tau<1$ the tax rate. Starting from one unit, deferral gives $1+((1+g_1)(1+g_2)-1)(1-\tau)$. Immediate taxation gives $(1+g_1(1-\tau))(1+g_2(1-\tau))$. Subtracting cancels the constant and linear terms, leaving

$$
\mathrm{TaxedOnce}(g_1, g_2, \tau) - \mathrm{TaxedTwice}(g_1, g_2, \tau) = \tau(1 - \tau) g_1 g_2 > 0.
$$

Comparing the German UCITS equity-ETF model rate $\tau_{\mathrm{ETF}} = 0.184625$ (applicable to `2x` `LQQp_EQ`) against the collateralized ETP rate $\tau_{\mathrm{ETP}} = 0.26375$ (`3x` `QQQ3m_EQ`):
1. For the same gain $g>0$, single-gain after-tax wealth is strictly higher for the `2x` ETF ($1 + g(1-\tau_{\mathrm{ETP}}) < 1 + g(1-\tau_{\mathrm{ETF}})$).
2. The two-gain tax-acceleration coefficient is strictly smaller: $\tau_{\mathrm{ETF}}(1 - \tau_{\mathrm{ETF}}) \approx 0.1505 < 0.1942 \approx \tau_{\mathrm{ETP}}(1 - \tau_{\mathrm{ETP}})$ — a **22.5% reduction** in this coefficient for identical positive gains. The identity gives no fixed saving per trade.

(Lean: `tax_acceleration_identity`, `tax_acceleration_strict`, `etp_tax_drag_exceeds_etf`, `etf_tax_accel_coeff_lt_etp`.)

---

## 4. Empirical Audit Evidence (Standalone 100% Sleeve)

The original search carries an explicit `UNADJUSTED` disclosure across ~45 exploratory variants (Bailey et al., 2017; Harvey and Liu, 2015).

### 4.1 Real 10-Year European Products (2016-12-19 to 2026-12-23, €100k start, tax model)

For each European date the simulation uses the latest strictly earlier US signal. It models trades at the adjusted open or close, charging 15 basis points per side unless marked otherwise. Invalid or extreme opens could be replaced by that day's close. Such replacements use later information. Without a frozen price panel and replacement log we cannot certify the open fills.

Compound annual growth (CAGR) uses terminal wealth after simulated liquidation. The model approximates cash rates and loss offsets. It omits separate fund prepayments and can miss accrued interest tax when fully invested. Daily net asset values (NAV) exclude terminal liquidation. Maximum drawdown (DD) and the daily mean divided by daily volatility and multiplied by $\sqrt{252}$ (Sharpe, zero reference rate) use those NAVs. Calmar divides CAGR by absolute DD. RT counts signal exits and PF divides summed winning by absolute losing trade profits before tax. Neither includes compulsory liquidation.

| Variant (100% Standalone Sleeve) | Net Liq. Value | Net CAGR | Max DD | Underwater (days) | Sharpe | Calmar | RT | PF |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`F6` 3× NDX (`QQQ3.MI` Open, 26.38% ETP)** | **€1,962,557** | **34.64%** | −42.3% | 549d | 0.86 | 0.82 | 28 | 3.78 |
| `F6` 3× NDX (`QQQ3.MI` Close, 26.38% ETP) | €1,727,294 | 32.93% | −50.4% | 598d | 0.84 | 0.65 | 28 | 4.21 |
| `F6` 3× NDX Spread Stress (50 bps/side) | €1,678,141 | 32.55% | −43.0% | 550d | 0.83 | 0.76 | 28 | 3.45 |
| **`F6` 2× NDX (`LQQ.PA` Open, 18.46% ETF)** | **€1,285,370** | **29.06%** | **−31.8%** | **541d** | **0.96** | **0.91** | 29 | **6.34** |
| `F6` 2× NDX (`LQQ.PA` Close, 18.46% ETF) | €1,121,055 | 27.31% | **−31.7%** | 557d | 0.92 | 0.86 | 29 | 5.53 |
| `F6` 2× NDX Spread Stress (50 bps/side) | €1,080,873 | 26.85% | −33.7% | 549d | 0.90 | 0.80 | 29 | 5.18 |
| B&H 3× NDX (`QQQ3.MI`, 26.38%) | €1,515,349 | 31.20% | −80.3% | 960d | 0.79 | 0.39 | 0 | — |
| B&H 2× NDX (`LQQ.PA`, 18.46%) | €1,154,896 | 27.69% | −61.2% | 849d | 0.84 | 0.45 | 0 | — |
| Benchmark: 1× NDX B&H (`SXRV.DE`, 18.46%) | €485,484 | 17.10% | −31.3% | 729d | 0.95 | 0.55 | 0 | — |
| Reference: All-World B&H (`VWRL.AS`, 18.46%) | €255,907 | 9.84% | −33.3% | 702d | 0.78 | 0.30 | 0 | — |

With 121 monthly deposits of €500 including the initial deposit, simulated terminal values were €340,126 for F6 3×, €273,982 for F6 2×, €146,369 for SXRV.DE and €107,066 for VWRL.AS. Raw account drawdowns would mix contributions with performance. In the lump-sum test, 2026 returns through December 23 before liquidation were −16.1% for F6 3× and +11.5% for F6 2×. In 2022 they were −35.6% and −20.5%, respectively.

### 4.2 18 Overlapping Ten-Year Windows (1999–2025) and 1,000× Block-Bootstrap Monte Carlo

| Strategy (100% Sleeve, EUR tax model) | Windows > 1× NDX | Median 10y CAGR | Worst 10y CAGR | 1999–2016 CAGR (DD) | Full-period DD | MC 5th-Pct CAGR | MC Median / 5th DD | MC loss > 50% |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`F6` 3× NDX (26.38% ETP)** | **16 / 18** | **19.16%** | +0.13% | 16.45% (−71.9% DD) | −71.9% | +6.8% | −63.9% / −83.8% | 89.8% |
| **`F6` 2× NDX (18.46% ETF)** | **16 / 18** | **15.71%** | **+4.05%** | **15.13% (−43.0% DD)** | **−43.0%** | **+10.1%** | **−45.5% / −66.2%** | **35.8%** |
| 1× NDX B&H (18.46% ETF) | — | 12.62% | −9.92% | 5.68% (−83.3% DD) | −83.3% | +6.4% | −31.9% / −51.1% | 5.6% |

The synthetic series uses reconstructed USD index signals and EUR returns. A one-session lag allocates the next close-to-close return, a different convention from European open fills. The 18 windows start each January from 1999 through 2016 and end in December of year ten. They overlap heavily. Both variants exceeded 1× CAGR in 16 windows. The 2× variant exceeded 3× on Sharpe in 17 windows and on CAGR in seven. The full drawdown series ends on 2026-10-26. For 1999–2016, CAGRs were 16.45% (3×), 15.13% (2×) and 5.68% (1×). In a separate comparison, none of nine inverse rules beat cash in any of the 18 windows. The coefficient identity alone cannot establish this outcome.

The bootstrap draws contiguous blocks of 20 daily returns with replacement from each European NAV series (open scenario, seed 42). Each of 1,000 paths is truncated to the original length. It neither generates new signals nor recomputes taxes and liquidation. The frequencies describe these resampled paths only.

![Growth and drawdowns of European products and synthetic paths](figures/fig_empirical_audit.png)

*Figure 2. (a) European CAGR with maximum drawdown in parentheses. (b) European Sharpe and Calmar ratios scaled by 100, absolute synthetic drawdown and the bootstrap frequency of drawdowns exceeding 50%.*

### 4.3 Sub-Daily Signal Checking Audit (2021–2026 1-Minute & Real Hourly Data) and S&P 500 Cross-Check

The minute study uses US TQQQ as a proxy for the 3× product across 1,269 sessions (2021-06-14 to 2026-07-02). The €482,449 scenario samples the fifth-to-last minute bar and fills at the next bar open. It cannot use the final close. A completed US signal followed by the next US open yields €454,542. Symmetric checks every 60, 30, 15 and 5 minutes yield €443,930, €433,097, €426,316 and €362,268 respectively. Checking only exits every 15 minutes with daily entries yields €470,213, above the next-open baseline. A blanket claim against all intraday variants would therefore be unwarranted.

Of 44 days with a 15-minute signal change, 16 reversed by the close. The simulation scales minute prices using same-day closing data, so it cannot establish real-time feasibility. The Milan-hour rows restrict the US proxy by time of day. A separate sample of 729 hourly Milan sessions cannot validate minute fills.

On the S&P 500, DBPG.DE and 3USL.MI recorded 41 and 44 signal exits. Their annual growth rates were 12.0% and 13.4%, with Sharpe ratios of 0.58 and 0.53, versus 12.1% and 0.87 for SXR8.DE. The comparison does not isolate a causal effect of index choice.

![US proxy under different sampling and execution rules](figures/fig_intraday_decay.png)

*Figure 3. TQQQ proxy in EUR, €100,000 initial capital and 15 basis points per side. The pre-close and next-open rules use different information. Milan labels refer to local time.*

### 4.4 Fixed Nasdaq-100 versus monthly sector rotation at 2× leverage

Could monthly sector selection protect F6 during a prolonged change in market leadership? We kept the daily F6 rule and replaced the single Nasdaq-100 allocation with three equal sector allocations. At each US month-end we ranked sectors by the arithmetic mean of their unleveraged 3-, 6- and 12-month returns in EUR. The universe comprised XLB, XLE, XLF, XLI, XLK, XLP, XLU, XLV and XLY, with XLRE and XLC eligible once each had 12 months of history.

Each selected sector used its own 2× USD series for trend and its own unleveraged USD returns for volatility. We checked both F6 conditions daily, including the recovery rule. A sector that failed both tests moved only its own proceeds to EUR cash. It could reinvest those proceeds on a fresh signal. The other allocations drifted until the next monthly reset to equal weights after costs and tax, including the cash reserved for inactive sectors.

We used Yahoo Finance adjusted US closes. For QQQ and each sector we doubled the daily USD return, deducted USD funding and a 1% annual charge prorated by calendar days, then converted the resulting level to EUR without hedging. A separate control used observed QLD prices and QQQ volatility. All decisions filled at the following US close. These simulations use a different execution time from the European study in Section 4.1.

We started with EUR 10,000 on 2016-12-27 and liquidated on 2026-12-24. We charged 15 basis points per side, taxed realized FIFO gains after loss offsets at 18.4625% and taxed positive cash interest daily at 26.375%. For the last 42 sessions we held the 2026-10-26 annual rates constant at 3.88% for USD and 2.44% for EUR while updating exchange rates.

| Allocation | Net EUR | CAGR | Max DD | Avg. cash | Trade sides |
| --- | ---: | ---: | ---: | ---: | ---: |
| Nasdaq-100 (modeled) | 105,682 | 26.62% | −34.27% | 18.59% | 56 |
| Three sectors (modeled) | 23,796 | 9.07% | −47.96% | 9.19% | 551 |
| Nasdaq-100 (QLD control) | 112,637 | 27.43% | −34.34% | 18.79% | 58 |

*F6 at 2× leverage. Drawdown uses daily account values after realized taxes and includes final liquidation. Each purchase or sale counts once, including partial trades and liquidation.*

The fixed Nasdaq-100 rule finished with 4.44 times the wealth of the sector strategy and a smaller drawdown. Trading costs explain little of the gap. With zero trading costs the respective CAGRs were 27.53% and 10.47%.

Technology (XLK) ranked in the top three at 74 of 120 scheduled selections. After daily filtering, the portfolio held XLK for 1,395 of 2,512 return intervals. Its average portfolio weight before leverage was 18.59%.

Figure 4 compares the two modeled rules over 17 overlapping ten-year windows, starting each January from 2000 to 2016 and ending in December of year ten. Nasdaq-100 had higher CAGR in 16 windows and smaller maximum drawdown in 13. Only in 2004–2013 did rotation earn more (7.27% versus 7.09%), with a deeper drawdown (−62.57% versus −39.13%). We retain Nasdaq-100 for F6. These overlapping observations provide no independent test of how either rule would fare during a future decade of technology underperformance.

![F6 wealth and annualized Nasdaq-100 lead by ten-year window](figures/fig_sector_comparison.png)

*Figure 4. Modeled F6 allocations. Panel (a) shows estimated proceeds after a hypothetical sale at each month-end and at the endpoints. Panel (b) shows the annualized return gap by starting year. Positive values favor Nasdaq-100.*

### 4.5 Optional Portfolio Wrapper (35/15/50 with Annual Rebalancing)

An optional allocation resets annually to 35% global equities (VWRL.AS proxy), 15% EUR cash and 50% F6. Over the European sample, the 3× version reached €724,158 (21.9% CAGR, −32.1% DD, Sharpe 0.84) and the 2× version €544,968 (18.5%, −25.8%, 0.95). Both the allocation and the rebalancing differ from the standalone comparison.

### 4.6 A 0.5% exit buffer for Amundi

The Amundi 2× indicator uses a 0.5% exit buffer by default. Let $h_t$ be its target after US close $t$, with 1 for invested and 0 for cash. Start in cash before the first complete observation. Set $k_t=1-0.005h_{t-1}$ and write $M_{n,t}$ for the $n$-session QLD moving average. The next target is 1 exactly when

$$
(C_t>k_t M_{200,t} \land \sigma_{20}<0.35)
\lor (C_t>k_t \max(M_{50,t},M_{20,t}) \land \sigma_{20}<0.28).
$$

A cash position still requires an ordinary F6 entry. Once invested, either clause can keep the position open. At 30% volatility and a 200-day average of USD 100, a QLD close of USD 99.80 preserves an existing position. At USD 99.50 the position closes. Neither price triggers a purchase. The volatility limits never move. Update the target at every US close, including Paris holidays, and use the latest completed target at the next Paris open.

We repeated the comparison for Amundi alone over 2,563 Paris sessions from 2016-12-19 to 2026-12-23. We started with EUR 10,000, traded fractional units at the open, charged 15 basis points per side and liquidated at the final close. We taxed realized gains after loss offsets at 18.4625% and applied a 26.375% tax to each day’s positive cash interest (actual/360). The last annual rate of 2.44% applies after 2026-10-26. TradingView supplied two missing Paris sessions in the adjusted Yahoo Finance series. These inputs and daily interest accounting differ from Section 4.1. The appropriate comparison here is the unbuffered 28.95% CAGR in the same run.

| Exit buffer | Net EUR | CAGR | Max DD | Exits | Quick reversals |
|---|---:|---:|---:|---:|---:|
| None (F6) | 127,453 | 28.95% | −31.79% | 29 | 28 |
| 0.5% | 132,706 | 29.47% | −33.06% | 26 | 23 |
| 1.0% | 122,850 | 28.48% | −37.88% | 23 | 18 |
| 1.5% | 125,509 | 28.76% | −32.67% | 20 | 13 |
| 2.0% | 124,342 | 28.63% | −32.67% | 20 | 13 |

*Amundi at the next Paris open. Drawdowns use daily closing values including final liquidation. Signal exits exclude liquidation. A quick reversal is a pair of successive switches at most three Paris sessions apart.*

The 0.5% buffer reduced the exit count by three and raised CAGR by 0.52 percentage points. The maximum drawdown deepened by 1.27 points. Exposure differed on only six Paris sessions (2018-10-19, 2018-11-09, 2019-01-30, 2022-07-27, 2022-12-15 and 2025-02-28). Wider buffers reduced turnover further but all earned less than F6.

On synthetic 2× exposure from 1999 through 2025, the buffer returned 19.44% annually versus 19.51% for F6. Maximum drawdowns were −42.26% and −46.03%, respectively. With fills at the next US close, the buffer improved CAGR in five of 18 overlapping decades and reduced drawdown in eleven. We examined 12 rules including F6 without correcting for selection. The evidence supports fewer switches in the Paris sample but does not establish a persistent return advantage.

The Python function `amundi_target` implements this extension. Disabling the buffer in the indicator restores the original F6 rule used elsewhere in this paper. The Lean results in Section 3 cover the original model only.

---

## 5. Limitations, Lean 4 Formalization, and Axiom Audit

### Key Limitations
The original European F6 study recorded only 28–29 signal exits over ten years. The additional sector test reuses much of that market history and has no independent holdout. Selection across roughly 45 variants, overlapping samples, proxy data and uncertain fills limit inference. A volatility threshold acts after observation and cannot cap overnight losses. The European comparison changes leverage, the US trend series, the product and the tax rate together.

### Lean 4 Verification and Axiom Audit

Lean 4 (v4.36.0) built LeveragedTrendVolCap with warnings treated as errors and no proof placeholders. The axiom audit covers all 29 public theorems. Each uses only the standard axioms listed below. Run `lake env lean checks/Audit.lean` after the build to inspect each `#print axioms` result.

```text
[propext, Classical.choice, Quot.sound]
```

**AI-assistance disclosure.** Peter Hense is the sole author and takes responsibility for the manuscript. AI coding agents assisted with drafting, code, figures and formalization. The Lean 4 kernel (v4.36.0) independently checked the proofs. The axiom audit covers the formal results only. The Python reference implements the rules and does not reproduce the historical data or the simulations.

**License.** Peter Hense licenses this work under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).

## References
- Avellaneda, M., and Zhang, S. (2010). Path-Dependence of Leveraged ETF Returns. *SIAM Journal on Financial Mathematics*, 1(1), 586–603. [DOI](https://doi.org/10.1137/090760805)
- Bailey, D. H., Borwein, J. M., López de Prado, M., and Zhu, Q. J. (2017). The Probability of Backtest Overfitting. *Journal of Computational Finance*, 20(4), 39–70. [DOI](https://doi.org/10.21314/JCF.2016.322)
- Faber, M. T. (2007). A Quantitative Approach to Tactical Asset Allocation. *Journal of Wealth Management*, 9(4), 69–79. [DOI](https://doi.org/10.3905/jwm.2007.674809)
- Harvey, C. R., and Liu, Y. (2015). Backtesting. *Journal of Portfolio Management*, 42(1), 13–28. [DOI](https://doi.org/10.3905/jpm.2015.42.1.013)
- Moreira, A., and Muir, T. (2017). Volatility-Managed Portfolios. *Journal of Finance*, 72(4), 1611–1644. [DOI](https://doi.org/10.1111/jofi.12513)
