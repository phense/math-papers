# Trading studies

[Leveraged Nasdaq-100 trend following](leveraged-trend-vol-cap/) compares two European products and includes a [TradingView indicator](leveraged-trend-vol-cap/tradingview/f6-amundi.md) for the Amundi 2× ETF. [Mega-cap regression channels](megacap-regression-satellite/) studies a manual alert and a trailing stop that activates after recovery.

## Reproduce the checks

Run these commands from either study directory. You need [uv](https://docs.astral.sh/uv/), [Lean via elan](https://lean-lang.org/install/) and [Tectonic](https://tectonic-typesetting.github.io/).

```sh
uv run python/strategy.py
uv run paper/figures/generate_figures.py
(cd lean && lake build && lake env lean checks/Audit.lean)
build=$(mktemp -d)
cp -R paper/latex/. "$build/"
(cd "$build" && tectonic main.tex)
echo "$build/main.pdf"
```

The Python checks exercise the decision rules. The figures use analytical examples and reported historical summaries. A full historical replay requires separate market data and simulation code. The Lean audit lists the axioms of each theorem. Its scope excludes historical performance, execution quality and future returns.

[Repository license](../../LICENSE)
