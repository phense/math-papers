# Amundi Nasdaq 2× · Trend & Vol

[Open the Pine v6 source](f6-amundi.pine) for the Amundi Nasdaq-100 Daily (2x) Leveraged UCITS ETF Acc, ISIN FR0010342592. The default adds a 0.5% exit buffer to F6. Disable **Use 0.5% SMA exit buffer** to reproduce the unbuffered paper rule. This manual indicator describes the F6 sleeve only. It has no access to positions or orders.

## Add the indicator

1. Open [EURONEXT:LQQ](https://www.tradingview.com/symbols/EURONEXT-LQQ/) or [XETR:L8I7](https://www.tradingview.com/symbols/XETR-L8I7/) with regular hours and standard candles. Start on **1D**. Intraday views also use US daily inputs.
2. Open the Pine Editor, create a blank indicator, replace the entire template with the source, save and select **Add to chart**. On macOS, from this directory, copy the file with the command below.
3. Check **US close** in the price dashboard. The chart markers show changes only. Use the Data Window for historical inputs. Settings let you move or hide the dashboard, hide markers or tint the price chart.

```sh
pbcopy < f6-amundi.pine
```

## Read the orange line on the Amundi chart

**Show projected QLD SMA 200** is on by default for LQQ and L8I7. The orange line uses the same US observation as the dashboard. Its value for each bar is the Amundi chart price multiplied by the QLD SMA 200 and divided by the adjusted QLD close. This preserves the relative distance exactly. When QLD closed 3% above its average, the Amundi chart price sits 3% above the line.

The line follows the local price on a developing bar and can look jagged because US and Paris closes occur at different times. This is a relative display, not a tradable EUR threshold. Compare the candle close to the line. An intraday wick touching it has no signal meaning. The original SMA in USD remains in the Data Window. A recovery can qualify below the orange line.

Enable **Show projected 0.5% trend buffer** for the dashed line at 99.5% of the orange level. It requires both the main projection and the exit buffer. Neither overlay affects signals or alerts. Hide any separate Amundi SMA study to avoid confusing it with the projection.

## Read the signal

**AMUNDI 2x** means a qualifying entry or a continuing position. **EUR CASH** means no position. Each target covers 100% of the F6 sleeve. A recovery signal can therefore apply below the 200-day average.

| Test | Adjusted AMEX:QLD close in USD | NASDAQ:QQQ volatility |
|---|---|---|
| Trend | Above SMA 200 | Below 35% |
| Recovery | Above both SMA 50 and SMA 20 | Below 28% |

The two PASS/FAIL rows show the original entry tests. For an existing position, multiply the moving averages in both rows by 0.995. If either adjusted test passes, keep the position. A close exactly at a buffered threshold fails that comparison. Volatility thresholds stay strict and unchanged. **HOLD** in the buffer row means both original entry tests failed and only the buffer kept the position. Historical bars show this in the Data Window as **Held by SMA buffer**. The rule follows model state, so it cannot infer a manual holding or a missed trade.

For example, with SMA 200 at USD 100, QLD at USD 99.80 and QQQ volatility at 30%, an existing position stays invested and a cash position stays in cash. At USD 99.50 the trend condition fails even for an existing position. At 35% volatility neither condition can hold.

Both US series use regular daily sessions with dividend adjustment. The dashboard gives each average and the percentage distance of QLD from it. The Amundi EUR quote never enters these tests. The lower pane shows annualized realized volatility in percent, using the sample standard deviation of 20 simple returns from 21 adjusted QQQ closes times the square root of 252. Green permits either test, amber permits trend only and red rules out both. Comparisons use unrounded inputs.

See [Section 4.6 of the paper](../paper/leveraged-trend-vol-cap.md#46-a-05-exit-buffer-for-amundi) for the exit rule and the paired comparison. The main tables and Lean model use the original unbuffered rule.

## Timing and alerts

- **Amundi chart.** Each bar uses the latest matching US daily close available at its open. A US close after the European session appears on the next local bar, potentially after a holiday. A closed European chart cannot refresh on US ticks. The indicator can replay up to four intervening US closes over European holidays. The chart shows only the net change. A longer data outage can leave the state uncertain until the next clear entry or exit. Check the date before relying on the panel.
- **US evening check.** Add a second copy to [NASDAQ:QQQ](https://www.tradingview.com/symbols/NASDAQ-QQQ/) on **1D**, standard candles and regular hours. The open daily bar keeps the last completed signal. At confirmation the script requires both US source timestamps to equal the host close. Feed delays or missing data can suppress an alert.
- **Optional alert.** Choose **Amundi Nasdaq 2x | Any switch** or a single direction. Use **Once per bar** for the Amundi chart or **Once per bar close** for QQQ daily. A new alert monitors future changes. The first valid observation sets the baseline silently. Delete and recreate old F6 alerts after updating the script. TradingView retains the original inputs and source on existing alerts.
- **CHECK DATA.** A timestamp mismatch, a US close at least five calendar days old relative to the bar cutoff, or an incomplete window suppresses the signal. Missing states never count as cash. When data resumes the script compares with the last valid target. A shared short feed delay may still pass the age check.

See TradingView's [data alignment documentation](https://www.tradingview.com/pine-script-docs/concepts/other-timeframes-and-data/) and [alert documentation](https://www.tradingview.com/pine-script-docs/concepts/alerts/).

## Local verification

From this folder, run the [regression test](test-f6-amundi.mjs) in a temporary directory. The PineTS adapter uses a shared synthetic session grid to test both cutoffs, early closes, missing data, averages, volatility, the two buffer settings, transitions across a European holiday, projected distances and display-only toggles. It cannot certify TradingView's compiler, feed synchronization or exchange calendars. In TradingView, compare a completed QQQ daily reading with the next Amundi bar carrying the same US date.

```sh
testdir=$(mktemp -d)
cp f6-amundi.pine test-f6-amundi.mjs "$testdir/"
npm install --prefix "$testdir" --ignore-scripts --no-audit --no-fund pinets@0.13.2
node "$testdir/test-f6-amundi.mjs"
```
