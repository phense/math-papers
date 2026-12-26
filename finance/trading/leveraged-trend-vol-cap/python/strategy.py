#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = [
#   "numpy>=2.0",
# ]
# ///
"""Self-contained reference implementation of the Volatility-Capped Trend-Following
Strategy (Solution A / F6 and conservative variant F8) for 2x and 3x Nasdaq-100 products.

Supported EUR instruments on Trading 212 (0.00% FX fee):
  - 3x Nasdaq-100: QQQ3m_EQ (IE00BLRPRL42, Borsa Italiana EUR, ETP, 0% TFS -> 26.375% DE tax)
    Signal pair: US TQQQ (trend MAs) + US QQQ (20d realized volatility)
  - 2x Nasdaq-100: LQQp_EQ  (FR0010342592, Euronext Paris EUR, UCITS Equity ETF, 30% TFS -> 18.4625% DE tax)
    Signal pair: US QLD  (trend MAs) + US QQQ (20d realized volatility)

Status:
  CONDITIONAL / RESEARCH-ONLY. Read-only computation; never places broker orders.
  Matches Lean 4 module `MathPapers.LeveragedTrendVolCap` (`lean/LeveragedTrendVolCap.lean`).

Run built-in verification tests:
  uv run python/strategy.py
"""

from __future__ import annotations

import math
from dataclasses import dataclass, replace
from typing import Literal, Sequence

import numpy as np

# ---------------------------------------------------------------------------
# Strategy Specification (Canonical Constants)
# ---------------------------------------------------------------------------

SMA_LONG: int = 200                   # Primary bull-market trend window (US trading days)
SMA_MID: int = 50                     # Early V-recovery medium trend window
SMA_SHORT: int = 20                   # Anti-falling-knife direction filter
VOL_WINDOW: int = 20                  # Realized volatility lookback on 1x QQQ (US closes)
VOL_CAP_CORE: float = 0.35            # 35% annualized QQQ vol cap for Bull Core
VOL_CAP_EARLY: float = 0.28           # 28% annualized QQQ vol cap for Early V-Recovery
AMUNDI_EXIT_FACTOR: float = 0.995     # Existing 2x position only, Section 4.6
TRADING_DAYS_PER_YEAR: float = 252.0

TAX_RATE_ETP: float = 0.26375         # German Abgeltungsteuer + Soli (0% Teilfreistellung)
TAX_RATE_EQUITY_ETF: float = 0.26375 * 0.70  # 18.4625% (30% Teilfreistellung)


@dataclass(frozen=True)
class InstrumentSpec:
    """Verified EUR instrument profile for German retail investors on Trading 212."""

    code: Literal["2x_ndx", "3x_ndx"]
    leverage: float
    t212_ticker: str
    isin: str
    exchange: str
    us_signal_ticker: str
    us_vol_ticker: str
    german_tax_rate: float


INSTRUMENTS: dict[str, InstrumentSpec] = {
    "3x_ndx": InstrumentSpec(
        code="3x_ndx",
        leverage=3.0,
        t212_ticker="QQQ3m_EQ",
        isin="IE00BLRPRL42",
        exchange="Borsa Italiana (EUR)",
        us_signal_ticker="TQQQ",
        us_vol_ticker="QQQ",
        german_tax_rate=TAX_RATE_ETP,
    ),
    "2x_ndx": InstrumentSpec(
        code="2x_ndx",
        leverage=2.0,
        t212_ticker="LQQp_EQ",
        isin="FR0010342592",
        exchange="Euronext Paris (EUR)",
        us_signal_ticker="QLD",
        us_vol_ticker="QQQ",
        german_tax_rate=TAX_RATE_EQUITY_ETF,
    ),
}


@dataclass(frozen=True)
class MarketSnapshot:
    """Strictly US-close (USD adjusted) snapshot evaluated after 22:00 CET."""

    lev_close: float                  # US TQQQ (for 3x) or US QLD (for 2x) adjusted close
    sma200: float
    sma50: float
    sma20: float
    qqq_vol20_ann: float              # 20-day annualized realized volatility of US QQQ


@dataclass(frozen=True)
class SignalDecision:
    """Deterministic sleeve allocation decision for the next European trading day."""

    bull_core: bool
    early_recovery: bool
    f6_invested: bool
    f6_sleeve_weight: float           # 1.0 (100% leveraged product) or 0.0 (100% EUR cash)
    f8_sleeve_weight: float           # 1.0 (Bull Core), 0.5 (Early Recovery only), or 0.0
    sleeve_beta_f6: float             # L * f6_sleeve_weight ∈ [0, L]
    sleeve_beta_f8: float             # L * f8_sleeve_weight ∈ [0, L]
    optional_35_15_50_beta_f6: float  # 0.35 + 0.50 * L * f6_sleeve_weight


def compute_snapshot(
    lev_adj_closes: Sequence[float],
    qqq_adj_closes: Sequence[float],
) -> MarketSnapshot:
    """Compute point-in-time US-close indicators with zero lookahead.

    Pass US TQQQ closes for 3x (`QQQ3m_EQ`) or US QLD closes for 2x (`LQQp_EQ`),
    paired with aligned US QQQ adjusted closes.
    """
    lev = np.asarray(lev_adj_closes, dtype=float)
    qqq = np.asarray(qqq_adj_closes, dtype=float)
    if len(lev) < SMA_LONG:
        raise ValueError(f"Need at least {SMA_LONG} leveraged closes, got {len(lev)}")
    if len(qqq) < VOL_WINDOW + 1:
        raise ValueError(f"Need at least {VOL_WINDOW + 1} QQQ closes, got {len(qqq)}")

    close = float(lev[-1])
    sma200 = float(np.mean(lev[-SMA_LONG:]))
    sma50 = float(np.mean(lev[-SMA_MID:]))
    sma20 = float(np.mean(lev[-SMA_SHORT:]))

    qqq_tail = qqq[-(VOL_WINDOW + 1) :]
    rets = np.diff(qqq_tail) / qqq_tail[:-1]
    vol20 = float(np.std(rets, ddof=1) * math.sqrt(TRADING_DAYS_PER_YEAR))
    return MarketSnapshot(
        lev_close=close,
        sma200=sma200,
        sma50=sma50,
        sma20=sma20,
        qqq_vol20_ann=vol20,
    )


def evaluate_signal(s: MarketSnapshot, leverage: float = 3.0) -> SignalDecision:
    """Evaluate Solution A (F6) and conservative variant (F8).

    Mirrors `bullCore`, `earlyRecovery`, `weightF6`, `weightF8`, `sleeveBeta_bounds`,
    and `portfolioBeta` in `lean/LeveragedTrendVolCap.lean`.
    """
    bull_core = (s.lev_close > s.sma200) and (s.qqq_vol20_ann < VOL_CAP_CORE)
    early_recovery = (
        (s.lev_close > s.sma50)
        and (s.lev_close > s.sma20)
        and (s.qqq_vol20_ann < VOL_CAP_EARLY)
    )
    f6_invested = bull_core or early_recovery
    f6_w = 1.0 if f6_invested else 0.0
    f8_w = 1.0 if bull_core else (0.5 if early_recovery else 0.0)
    return SignalDecision(
        bull_core=bull_core,
        early_recovery=early_recovery,
        f6_invested=f6_invested,
        f6_sleeve_weight=f6_w,
        f8_sleeve_weight=f8_w,
        sleeve_beta_f6=leverage * f6_w,
        sleeve_beta_f8=leverage * f8_w,
        optional_35_15_50_beta_f6=0.35 + 0.50 * leverage * f6_w,
    )


def amundi_target(s: MarketSnapshot, was_invested: bool, *, use_buffer: bool = True) -> bool:
    """Return the next 2x target for a complete US session (Section 4.6).

    Start in cash. Pass the previous US target even on Paris holidays.
    Use adjusted QLD prices and QQQ volatility. The default matches the
    chart indicator. Set use_buffer=False for the original F6 rule.
    """
    if was_invested and use_buffer:
        s = replace(s, sma200=s.sma200 * AMUNDI_EXIT_FACTOR,
                    sma50=s.sma50 * AMUNDI_EXIT_FACTOR,
                    sma20=s.sma20 * AMUNDI_EXIT_FACTOR)
    return evaluate_signal(s, leverage=2.0).f6_invested


def tax_acceleration_loss(g1: float, g2: float, tau: float) -> float:
    """Exact terminal wealth loss from realizing gain g1 before compounding g2.

    Proved in Lean (`tax_acceleration_identity`):
        taxedOnce(g1, g2, tau) - taxedTwice(g1, g2, tau) == tau * (1 - tau) * g1 * g2.
    """
    taxed_once = 1.0 + ((1.0 + g1) * (1.0 + g2) - 1.0) * (1.0 - tau)
    taxed_twice = (1.0 + g1 * (1.0 - tau)) * (1.0 + g2 * (1.0 - tau))
    return taxed_once - taxed_twice


def _self_test() -> None:
    # 1. Bull core active for both 3x and 2x
    snap_bull = MarketSnapshot(100.0, 90.0, 95.0, 98.0, 0.22)
    d3 = evaluate_signal(snap_bull, leverage=3.0)
    d2 = evaluate_signal(snap_bull, leverage=2.0)
    assert d3.bull_core and math.isclose(d3.sleeve_beta_f6, 3.0) and math.isclose(d3.optional_35_15_50_beta_f6, 1.85)
    assert d2.bull_core and math.isclose(d2.sleeve_beta_f6, 2.0) and math.isclose(d2.optional_35_15_50_beta_f6, 1.35)

    # 2. High-vol circuit breaker forces cash even above SMA-200
    d_hv = evaluate_signal(MarketSnapshot(100.0, 90.0, 95.0, 98.0, 0.36), leverage=2.0)
    assert (not d_hv.f6_invested) and d_hv.sleeve_beta_f6 == 0.0 and math.isclose(d_hv.optional_35_15_50_beta_f6, 0.35)

    # 3. Calm early V-recovery below SMA-200 (F6=1.0, F8=0.5)
    d_er = evaluate_signal(MarketSnapshot(85.0, 95.0, 80.0, 82.0, 0.24), leverage=2.0)
    assert (not d_er.bull_core) and d_er.early_recovery
    assert d_er.f6_sleeve_weight == 1.0 and d_er.f8_sleeve_weight == 0.5 and math.isclose(d_er.sleeve_beta_f8, 1.0)

    # 4. Anti-falling-knife guard blocks entry when close <= SMA-20
    d_fk = evaluate_signal(MarketSnapshot(81.0, 95.0, 80.0, 82.0, 0.24), leverage=3.0)
    assert (not d_fk.f6_invested) and d_fk.f6_sleeve_weight == 0.0

    # 5. Parity with Lean tax_acceleration_identity & 2x ETF < 3x ETP tax acceleration
    g1, g2 = 0.40, 0.50
    loss_etf = tax_acceleration_loss(g1, g2, TAX_RATE_EQUITY_ETF)
    loss_etp = tax_acceleration_loss(g1, g2, TAX_RATE_ETP)
    assert math.isclose(loss_etp, TAX_RATE_ETP * (1.0 - TAX_RATE_ETP) * g1 * g2, rel_tol=1e-12)
    assert loss_etf < loss_etp

    # 6. Snapshot computation on synthetic monotone series
    lev_ser = np.linspace(50.0, 100.0, 210)
    qqq_ser = np.linspace(300.0, 360.0, 210)
    snap = compute_snapshot(lev_ser, qqq_ser)
    dec = evaluate_signal(snap, leverage=INSTRUMENTS["2x_ndx"].leverage)
    assert dec.bull_core and dec.f6_invested and snap.qqq_vol20_ann < 0.05

    # 7. A close in the band can preserve a position but cannot open one.
    band = MarketSnapshot(99.8, 100.0, 105.0, 105.0, 0.30)
    assert amundi_target(band, True) and not amundi_target(band, False)
    assert not amundi_target(band, True, use_buffer=False)
    assert not amundi_target(replace(band, lev_close=99.5), True)
    assert not amundi_target(replace(band, qqq_vol20_ann=0.35), True)

    # 8. Recovery below SMA 200 still requires both short averages and low vol.
    recovery = MarketSnapshot(99.8, 110.0, 100.0, 100.0, 0.27)
    assert amundi_target(recovery, True) and not amundi_target(recovery, False)
    assert not amundi_target(replace(recovery, sma50=101.0), True)
    assert not amundi_target(replace(recovery, sma20=101.0), True)
    assert not amundi_target(replace(recovery, qqq_vol20_ann=0.28), True)

    print("All LeveragedTrendVolCap (2x & 3x) reference checks passed (8/8).")


if __name__ == "__main__":
    _self_test()
