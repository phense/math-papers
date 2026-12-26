#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = [
#   "matplotlib>=3.9",
#   "numpy>=2.0",
# ]
# ///
"""Reproducible figures for `megacap-regression-satellite`.

Generates matched vector PDFs in `../latex/figures/` and 300 DPI opaque white PNGs
in `./`. Strictly separates mathematical schematics (matching Lean 4 definitions)
from audited 2010-2026 point-in-time backtest results.
"""

from __future__ import annotations

from pathlib import Path

import matplotlib as mpl
import matplotlib.pyplot as plt
import numpy as np

PALETTE = {
    "navy": "#12488C",
    "vermilion": "#C84B31",
    "teal": "#1B7F79",
    "amber": "#C98A1A",
    "slate": "#4A5568",
    "light_gray": "#CBD5E0",
}


def configure_style() -> None:
    mpl.rcParams.update(
        {
            "text.usetex": False,
            "mathtext.fontset": "cm",
            "font.family": "serif",
            "font.serif": ["STIXGeneral", "DejaVu Serif", "Times New Roman"],
            "axes.unicode_minus": True,
            "font.size": 9.0,
            "axes.labelsize": 9.0,
            "axes.titlesize": 9.5,
            "xtick.labelsize": 8.0,
            "ytick.labelsize": 8.0,
            "legend.fontsize": 7.6,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "axes.linewidth": 0.7,
            "xtick.major.width": 0.7,
            "ytick.major.width": 0.7,
            "grid.linewidth": 0.4,
            "grid.alpha": 0.25,
            "pdf.fonttype": 42,
            "svg.fonttype": "path",
            "savefig.dpi": 300,
            "figure.facecolor": "white",
            "axes.facecolor": "white",
        }
    )


def save_figure(fig: plt.Figure, name: str, png_dir: Path, pdf_dir: Path) -> None:
    png_dir.mkdir(parents=True, exist_ok=True)
    pdf_dir.mkdir(parents=True, exist_ok=True)
    fig.savefig(pdf_dir / f"{name}.pdf", metadata={"Creator": "math-papers", "CreationDate": None})
    fig.savefig(png_dir / f"{name}.png", dpi=300, facecolor="white", transparent=False)
    plt.close(fig)


def build_channel_and_tsl_figure(png_dir: Path, pdf_dir: Path) -> None:
    """Fig 1: Synthetic OLS channel + two-phase Post-Regression TSL & locked-gain threshold."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.1, 2.9), constrained_layout=True)

    # Panel A: Deterministic schematic illustrating Phase 1 (WAITING_FOR_REG) -> Phase 2 (TSL_ARMED)
    t = np.arange(0, 120, dtype=float)
    reg = 100.0 + 0.50 * t
    sigma = 14.0
    lower3 = reg - 3.0 * sigma

    # Piecewise smooth trajectory: drop below -3sigma at t=20, deeper trough at t=36,
    # recovers to reg at t=64 (TSL armed), surges to peak at t=96, triggers 25% TSL at t=110
    knots_t = [0, 10, 20, 36, 52, 64, 82, 96, 110, 119]
    knots_p = [108, 96, 66, 48, 86, 134, 185, 224, 166, 152]
    price = np.interp(t, knots_t, knots_p)

    # Compute exact Phase 2 TSL ratchet from t=64 onward (tsl=25%)
    arm_idx = int(np.argmax((t >= 20) & (price >= reg)))
    tsl_t, tsl_stop = [], []
    peak = price[arm_idx]
    sell_idx = None
    for i in range(arm_idx, len(t)):
        peak = max(peak, price[i])
        st = peak * 0.75
        tsl_t.append(t[i])
        tsl_stop.append(st)
        if price[i] <= st and sell_idx is None:
            sell_idx = i
            break

    ax1.fill_between(t, lower3, reg + 3 * sigma, color=PALETTE["light_gray"], alpha=0.22)
    ax1.plot(t, reg, color=PALETTE["slate"], lw=1.1, ls="--", label=r"OLS line $\hat{y}_t$")
    ax1.plot(t, lower3, color=PALETTE["amber"], lw=1.0, ls=":", label=r"$-3\sigma$ band")
    ax1.plot(t, price, color=PALETTE["navy"], lw=1.6, label="Price path")
    ax1.plot(tsl_t, tsl_stop, color=PALETTE["vermilion"], lw=1.4, ls="-.", label="25% trigger")

    ax1.scatter([20], [price[20]], color=PALETTE["teal"], s=28, zorder=5)
    ax1.scatter([arm_idx], [price[arm_idx]], color=PALETTE["amber"], s=28, zorder=5)
    if sell_idx is not None:
        ax1.scatter([sell_idx], [price[sell_idx]], color=PALETTE["vermilion"], s=32, marker="x", zorder=6)
        ax1.annotate("Exit\nsignal", xy=(sell_idx, price[sell_idx]), xytext=(sell_idx - 22, 110),
                     fontsize=7.0, color=PALETTE["vermilion"],
                     arrowprops=dict(arrowstyle="->", color=PALETTE["vermilion"], lw=0.7))

    ax1.annotate("Alert\n(≤ −3σ)", xy=(20, price[20]), xytext=(3, 35), fontsize=7.0, color=PALETTE["teal"],
                 arrowprops=dict(arrowstyle="->", color=PALETTE["teal"], lw=0.7))
    ax1.annotate("Arm TSL", xy=(arm_idx, price[arm_idx]), xytext=(46, 178), fontsize=7.0, color=PALETTE["amber"],
                 arrowprops=dict(arrowstyle="->", color=PALETTE["amber"], lw=0.7))
    ax1.text(37, 25, "Phase 1:\nno stop", fontsize=6.8, ha="center", color=PALETTE["slate"])

    ax1.set_xlim(0, 119)
    ax1.set_ylim(15, 245)
    ax1.set_xlabel("Time index (schematic)")
    ax1.set_ylabel("Price (normalized)")
    ax1.set_title("(a) OLS channel & two-phase TSL")
    ax1.grid(True)
    ax1.legend(frameon=False, loc="upper left", ncol=2, columnspacing=0.8)

    # Panel B: Analytic Locked-Gain Floor (Lean Theorem `locked_gain_after_recovery`)
    ratio = np.linspace(1.0, 2.2, 250)  # reg0 / entryPrice
    for delta, col, ls, lbl in [
        (0.15, PALETTE["teal"], ":", r"$\delta = 15\%$"),
        (0.25, PALETTE["navy"], "-", r"$\delta = 25\%$ (default)"),
        (0.35, PALETTE["vermilion"], "--", r"$\delta = 35\%$"),
    ]:
        ax2.plot(ratio, (1.0 - delta) * ratio, color=col, lw=1.6, ls=ls, label=lbl)

    ax2.axhline(1.0, color=PALETTE["slate"], lw=0.9, ls="-", alpha=0.65)
    ax2.scatter([4.0 / 3.0], [1.0], color=PALETTE["navy"], s=32, zorder=5)
    ax2.annotate(r"Break-even at $\frac{4}{3}$ (+33.3%)", xy=(4.0 / 3.0, 1.0), xytext=(1.42, 0.72),
                 fontsize=7.3, color=PALETTE["navy"],
                 arrowprops=dict(arrowstyle="->", color=PALETTE["navy"], lw=0.75))

    ax2.set_xlim(1.0, 2.2)
    ax2.set_ylim(0.60, 1.95)
    ax2.set_xlabel(r"Recovery ratio $\hat{y}_{t_0} / P_{\mathrm{entry}}$")
    ax2.set_ylabel(r"Trigger bound $(1-\delta)\hat{y}_{t_0} / P_{\mathrm{entry}}$")
    ax2.set_title("(b) Conditional break-even")
    ax2.grid(True)
    ax2.legend(frameon=False, loc="upper left")

    save_figure(fig, "fig_channel_and_tsl", png_dir, pdf_dir)


def build_empirical_audit_figure(png_dir: Path, pdf_dir: Path) -> None:
    """Fig 2: Audited multi-start consistency (2016-2023) & Later window (2021-2026)."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.1, 3.0), constrained_layout=True)

    # Panel A: Multi-start EUR after-tax CAGR (2016..2023 through Oct 2026, audited table)
    years = np.array([2016, 2017, 2018, 2019, 2020, 2021, 2022, 2023])
    spy_cagr = [13.07, 12.62, 13.53, 15.30, 13.06, 14.54, 10.24, 16.99]
    gold10 = [13.93, 13.62, 14.68, 16.62, 14.70, 16.55, 12.67, 22.47]
    silver5 = [13.43, 13.49, 14.55, 16.49, 14.51, 16.37, 12.45, 19.08]

    ax1.plot(years, gold10, color=PALETTE["navy"], lw=1.8, marker="o", ms=4.2, label="10y Gold (25%)")
    ax1.plot(years, silver5, color=PALETTE["teal"], lw=1.4, ls="--", marker="s", ms=3.6, label="5y mega-cap (25%)")
    ax1.plot(years, spy_cagr, color=PALETTE["amber"], lw=1.5, ls=":", marker="^", ms=4.0, label="S&P 500 ETF (SPY)")

    ax1.set_xticks(years)
    ax1.set_xticklabels([str(y)[2:] for y in years])
    ax1.set_xlabel("Start year (20xx through Oct 2026)")
    ax1.set_ylabel("Net EUR CAGR after tax (%)")
    ax1.set_title("(a) Multi-start consistency (8/8 > SPY)")
    ax1.set_ylim(9.0, 24.5)
    ax1.grid(True)
    ax1.legend(frameon=False, loc="upper left")

    # Panel B: Later window (2021-06..2026-10) EUR after-tax CAGR & Sharpe
    variants = [
        "5y mega-cap (30%)",
        "10y Gold (25%)",
        "5y mega-cap (25%)",
        "Nasdaq-100 ETF",
        "S&P 500 ETF",
        "Mid-Cap $50B–250B",
        "Opt. 50-Slot ($20B)",
        "Cash, trail 25%",
        "Cash, line exit",
    ]
    oos_cagr = [15.38, 14.98, 14.92, 14.81, 12.80, 11.16, 7.53, 4.86, 3.17]
    oos_sh = [0.98, 0.95, 0.93, 0.77, 0.88, 0.80, 0.54, 0.30, 0.23]
    cols = [
        PALETTE["teal"], PALETTE["navy"], PALETTE["teal"], PALETTE["amber"], PALETTE["amber"],
        PALETTE["vermilion"], PALETTE["vermilion"], PALETTE["slate"], PALETTE["slate"],
    ]

    y = np.arange(len(variants))
    bars = ax2.barh(y, oos_cagr, color=cols, height=0.62)
    ax2.axvline(12.80, ymin=0.59, color=PALETTE["amber"], lw=0.9, ls="--", alpha=0.8)
    ax2.set_yticks(y)
    ax2.set_yticklabels(variants, fontsize=7.4)
    ax2.invert_yaxis()
    ax2.set_xlim(0, 26.5)
    ax2.set_xlabel("EUR CAGR (%)")
    ax2.set_title("(b) June 2021 to Oct 2026")
    ax2.grid(True, axis="x")
    for bar, c, sh in zip(bars, oos_cagr, oos_sh):
        ax2.text(c + 0.35, bar.get_y() + bar.get_height() / 2,
                 f"{c:.1f}% (Sh {sh:.2f})", va="center", fontsize=6.7, color=PALETTE["slate"])

    save_figure(fig, "fig_empirical_audit", png_dir, pdf_dir)


def main() -> None:
    configure_style()
    png_dir = Path(__file__).resolve().parent
    pdf_dir = png_dir.parent / "latex" / "figures"
    build_channel_and_tsl_figure(png_dir, pdf_dir)
    build_empirical_audit_figure(png_dir, pdf_dir)
    print("Generated figures for megacap-regression-satellite.")


if __name__ == "__main__":
    main()
