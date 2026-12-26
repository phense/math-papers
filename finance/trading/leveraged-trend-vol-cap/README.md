# Volatility-Capped Trend Following on 2x and 3x Daily-Reset Nasdaq-100 Products under German Retail Taxation

Peter Hense · 2026-12-26

[PDF](paper/leveraged-trend-vol-cap.pdf) · [Read online](paper/leveraged-trend-vol-cap.md) · [LaTeX sources](paper/latex/main.tex) · [Lean proofs](lean/LeveragedTrendVolCap.lean) · [Python](python/strategy.py) · [Figures](paper/figures/generate_figures.py) · [Verification guide](../README.md#reproduce-the-checks)

The study compares two leveraged Nasdaq-100 products and a monthly sector rotation. Section 4.6 examines how a 0.5% moving-average exit buffer changes turnover and drawdown for Amundi 2×.

## Amundi 2× indicator

[Installation and signal guide](tradingview/f6-amundi.md) · [Pine Script v6](tradingview/f6-amundi.pine) · [PineTS regression test](tradingview/test-f6-amundi.mjs)

The chart uses adjusted QLD prices for trend and recovery and QQQ returns for realized volatility. The orange line projects the relative distance to QLD’s 200-day average onto the Amundi chart. The indicator displays signals only.

The indicator and Python `amundi_target` default to the 0.5% exit buffer. It applies to all three moving averages while invested. Entries and volatility limits stay unchanged. Disable **Use 0.5% SMA exit buffer** to match the original F6 signal in the main comparison. The paired test in Section 4.6 uses a separate Paris sample and accounting convention. Only six sessions changed exposure.

The 29 Lean theorems cover the original model, including its allocation bounds and wealth identities. The buffered extension has Python and PineTS tests.
