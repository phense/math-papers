# Mega-Cap Regression-Channel Dislocations and Post-Regression Trailing Stops as a Core-Satellite Overlay

Peter Hense · 2026-12-26

[PDF](paper/megacap-regression-satellite.pdf) · [Read online](paper/megacap-regression-satellite.md) · [LaTeX sources](paper/latex/main.tex) · [Lean proofs](lean/MegacapRegressionSatellite.lean) · [Python](python/strategy.py) · [Figures](paper/figures/generate_figures.py) · [Verification guide](../README.md#reproduce-the-checks)

A large drop below a rising regression line triggers a manual review. A trailing stop activates only when the price recovers to the fitted line. The paired comparison covers eight positions, five still open at the endpoint.

## Scope

The Python reference computes the channel, eligibility checks and stop transitions. The 23 Lean theorems cover least squares, rescaling, the stop rule and a one-period allocation identity. The historical sample is too small to establish persistent excess returns. The scanner places no orders.
