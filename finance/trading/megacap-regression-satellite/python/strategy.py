#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = [
#   "numpy>=2.0",
# ]
# ///
"""Self-contained reference implementation of the Mega-Cap OLS Regression-Channel
Satellite Overlay (`Satelliten-Scanner`: 10y Gold / 5y Silver + Post-Regression TSL).

Purpose:
  Concise, dependency-minimal executable specification designed so both human readers
  and other AI models can inspect the exact OLS channel equations, Mega-Cap eligibility
  gate, two-phase Post-Regression Trailing Stop automaton, and invariants in one file.

Status:
  CONDITIONAL / MANUAL ALERT OVERLAY (read-only signal scanner; never places orders).
  Matches Lean 4 module `MathPapers.MegacapRegressionSatellite`
  (`lean/MegacapRegressionSatellite.lean`).

Run built-in verification tests:
  uv run python/strategy.py
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Literal, Sequence

import numpy as np

# ---------------------------------------------------------------------------
# Strategy Specification (Canonical Constants)
# ---------------------------------------------------------------------------

GOLD_WINDOW_DAYS: int = 2500          # 10-year linear OLS channel (US trading days)
SILVER_WINDOW_DAYS: int = 1250        # 5-year linear OLS channel (same Mega-Cap universe)
MCAP_FLOOR_USD: float = 250e9         # >= $250B market capitalization...
TOP_MCAP_RANK: int = 10               # ...or Top-10 US equity by market capitalization
Z_ENTRY_THRESHOLD: float = -3.0       # Trigger when z <= -3.0 sigma
DEFAULT_TSL_PCT: float = 0.25         # 25% close-based trailing stop armed post-recovery
MAX_SLOTS: int = 50                   # Hard portfolio cap (historically <= 6 open Gold)

PhaseName = Literal["WAITING_FOR_REG", "TSL_ARMED", "SELL_SIGNAL"]


@dataclass(frozen=True)
class ChannelMetrics:
    """Exact closed-form OLS linear channel metrics on uniform grid x = 0, ..., N-1."""

    window: int
    close: float
    reg_line: float
    slope: float
    std: float                        # Population residual std (ddof = 0)
    z_score: float
    lower_3sigma: float
    signal_active: bool


@dataclass(frozen=True)
class PositionState:
    """Two-phase Post-Regression Trailing Stop position state."""

    phase: PhaseName
    entry_price: float
    tsl_pct: float = DEFAULT_TSL_PCT
    peak_close: float | None = None
    stop_price: float | None = None
    exit_price: float | None = None


def is_megacap_eligible(market_cap_usd: float, mcap_rank: int) -> bool:
    """Universe eligibility gate: market cap >= $250B OR Top-10 US rank."""
    return (market_cap_usd >= MCAP_FLOOR_USD) or (1 <= mcap_rank <= TOP_MCAP_RANK)


def compute_ols_channel(closes: Sequence[float]) -> ChannelMetrics:
    """Compute exact closed-form rolling OLS channel (ddof=0) on the tail window.

    Mirrors `olsSlope`, `olsIntercept`, `olsFit`, `olsStd`, and `zScore` in
    `lean/MegacapRegressionSatellite.lean`.
    """
    y = np.asarray(closes, dtype=float)
    n = len(y)
    if n < 2:
        raise ValueError(f"Need at least 2 closes for OLS channel, got {n}")

    x = np.arange(n, dtype=float)
    x_mean = (n - 1) / 2.0
    y_mean = float(np.mean(y))
    dx = x - x_mean
    sxx = float(np.dot(dx, dx))
    sxy = float(np.dot(dx, y - y_mean))

    slope = sxy / sxx
    intercept = y_mean - slope * x_mean
    fitted = intercept + slope * x
    resid = y - fitted
    std = float(np.sqrt(np.mean(resid * resid)))  # ddof = 0

    close = float(y[-1])
    reg_line = float(fitted[-1])
    lower_3sigma = reg_line - 3.0 * std
    z_score = (close - reg_line) / std if std > 0.0 else 0.0

    signal_active = (slope > 0.0) and (lower_3sigma > 0.0) and (z_score <= Z_ENTRY_THRESHOLD)
    return ChannelMetrics(
        window=n,
        close=close,
        reg_line=reg_line,
        slope=slope,
        std=std,
        z_score=z_score,
        lower_3sigma=lower_3sigma,
        signal_active=signal_active,
    )


def classify_tier(
    market_cap_usd: float,
    mcap_rank: int,
    closes_10y: Sequence[float] | None,
    closes_5y: Sequence[float] | None,
) -> Literal["GOLD", "SILVER", "NONE"]:
    """Classify a US equity into Gold (10y), Silver (5y, non-Gold), or None."""
    if not is_megacap_eligible(market_cap_usd, mcap_rank):
        return "NONE"
    if closes_10y is not None and len(closes_10y) >= GOLD_WINDOW_DAYS:
        if compute_ols_channel(closes_10y[-GOLD_WINDOW_DAYS:]).signal_active:
            return "GOLD"
    if closes_5y is not None and len(closes_5y) >= SILVER_WINDOW_DAYS:
        if compute_ols_channel(closes_5y[-SILVER_WINDOW_DAYS:]).signal_active:
            return "SILVER"
    return "NONE"


def step_position(state: PositionState, close: float, reg_line: float) -> PositionState:
    """Advance the two-phase Post-Regression Trailing Stop automaton by one close.

    Mirrors `stepPos` in `lean/MegacapRegressionSatellite.lean`:
      - Phase 1 (WAITING_FOR_REG): no stop loss while close < reg_line.
      - Transition: first close >= reg_line arms TSL with peak_close = close.
      - Phase 2 (TSL_ARMED): peak ratchets upward; close <= peak * (1 - tsl_pct) -> SELL.
    """
    if state.phase == "SELL_SIGNAL":
        return state
    if state.phase == "WAITING_FOR_REG":
        if close >= reg_line:
            return PositionState(
                phase="TSL_ARMED",
                entry_price=state.entry_price,
                tsl_pct=state.tsl_pct,
                peak_close=close,
                stop_price=close * (1.0 - state.tsl_pct),
            )
        return state

    assert state.peak_close is not None
    new_peak = max(state.peak_close, close)
    new_stop = new_peak * (1.0 - state.tsl_pct)
    if close <= new_stop:
        return PositionState(
            phase="SELL_SIGNAL",
            entry_price=state.entry_price,
            tsl_pct=state.tsl_pct,
            peak_close=new_peak,
            stop_price=new_stop,
            exit_price=close,
        )
    return PositionState(
        phase="TSL_ARMED",
        entry_price=state.entry_price,
        tsl_pct=state.tsl_pct,
        peak_close=new_peak,
        stop_price=new_stop,
    )


def _self_test() -> None:
    # 1. Exact split-adjustment invariance (Lean theorem `zScore_split_invariant`)
    rng = np.random.default_rng(42)
    base = 100.0 + 0.08 * np.arange(2500) + rng.normal(0.0, 8.0, 2500)
    base[-1] = base[-2] - 40.0  # deep crash below -3 sigma
    c1 = compute_ols_channel(base)
    c2 = compute_ols_channel(base * 4.0)
    assert math.isclose(c1.z_score, c2.z_score, rel_tol=1e-12)
    assert c1.signal_active and c2.signal_active

    # 2. Normal equations (residuals sum to 0 and orthogonal to x)
    x = np.arange(len(base), dtype=float)
    fitted = (np.mean(base) - c1.slope * np.mean(x)) + c1.slope * x
    resid = base - fitted
    assert abs(float(np.sum(resid))) < 1e-8
    assert abs(float(np.dot(x, resid))) < 1e-5

    # 3. Phase 1 never stops out on deep crash (Lean theorem `waiting_never_sells`)
    pos = PositionState(phase="WAITING_FOR_REG", entry_price=100.0, tsl_pct=0.25)
    pos = step_position(pos, close=55.0, reg_line=150.0)
    assert pos.phase == "WAITING_FOR_REG"

    # 4. Recovery arms TSL; peak ratchets monotonically; 25% drop triggers SELL
    pos = step_position(pos, close=152.0, reg_line=150.0)
    assert pos.phase == "TSL_ARMED" and pos.peak_close == 152.0
    pos = step_position(pos, close=200.0, reg_line=155.0)
    assert pos.phase == "TSL_ARMED" and pos.peak_close == 200.0 and pos.stop_price == 150.0
    pos = step_position(pos, close=149.0, reg_line=160.0)
    assert pos.phase == "SELL_SIGNAL" and pos.exit_price == 149.0

    # 5. Mega-Cap universe filter
    assert is_megacap_eligible(300e9, 25)
    assert is_megacap_eligible(180e9, 9)
    assert not is_megacap_eligible(120e9, 45)

    print("All MegacapRegressionSatellite reference checks passed (5/5).")


if __name__ == "__main__":
    _self_test()
