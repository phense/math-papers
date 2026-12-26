#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = [
#   "matplotlib>=3.9",
#   "numpy>=2.0",
# ]
# ///
"""Reproducible figures for `leveraged-trend-vol-cap` (2x LQQp_EQ & 3x QQQ3m_EQ).

Generates matched vector PDFs in `../latex/figures/` and 300 DPI opaque white PNGs
in `./`. Strictly separates analytic curves (matching Lean 4 theorems) from audited
historical backtest metrics (100% standalone sleeve, 2016-2026 real EU products,
1999-2026 18 rolling decades, 1,000x Monte Carlo, 2021-2026 1-min intraday audit
and matched Nasdaq/sector simulations).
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
            "legend.fontsize": 7.7,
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


def build_vol_decay_and_signal_figure(png_dir: Path, pdf_dir: Path) -> None:
    """Fig 1: Analytic quadratic volatility drag (+2x vs +3x vs -3x) & F6/F8 state diagram."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.1, 2.85), constrained_layout=True)

    sigma = np.linspace(0.0, 0.60, 400)
    drag_long2 = 1.0 * sigma**2 * 100.0
    drag_long3 = 3.0 * sigma**2 * 100.0
    drag_short3 = 6.0 * sigma**2 * 100.0

    ax1.plot(sigma * 100, drag_short3, color=PALETTE["vermilion"], lw=1.7, ls="--",
             label=r"Inverse $-3\times$: $6\sigma^2$")
    ax1.plot(sigma * 100, drag_long3, color=PALETTE["navy"], lw=1.8, ls="-",
             label=r"Long $+3\times$: $3\sigma^2$")
    ax1.plot(sigma * 100, drag_long2, color=PALETTE["teal"], lw=1.7, ls=":",
             label=r"Long $+2\times$: $\sigma^2$")

    ax1.axvline(28.0, ymax=0.52, color=PALETTE["teal"], lw=1.0, ls="-.", alpha=0.85)
    ax1.axvline(35.0, ymax=0.52, color=PALETTE["amber"], lw=1.1, ls="-.", alpha=0.95)
    ax1.text(27.0, 120, "28%", color=PALETTE["teal"], fontsize=7.6, ha="right")
    ax1.text(36.0, 120, "35%", color=PALETTE["amber"], fontsize=7.6, ha="left")
    ax1.annotate("3x at 28%: 23.5%\n(2x: only 7.8%)", xy=(28, 3 * 0.28**2 * 100), xytext=(3, 68),
                 fontsize=6.9, color=PALETTE["teal"],
                 arrowprops=dict(arrowstyle="->", color=PALETTE["teal"], lw=0.7))


    ax1.set_xlim(0, 60)
    ax1.set_ylim(0, 220)
    ax1.set_xlabel(r"QQQ 20-day annualized vol $\sigma_{20}$ (%)")
    ax1.set_ylabel("Annualized quadratic drag (%/yr)")
    ax1.set_title("(a) Quadratic approximation")
    ax1.grid(True)
    ax1.legend(frameon=False, loc="upper left")

    ax2.broken_barh([(0, 35)], (2.05, 0.8), facecolors=PALETTE["navy"], alpha=0.85)
    ax2.broken_barh([(35, 20)], (2.05, 0.8), facecolors=PALETTE["light_gray"], alpha=0.75)
    ax2.broken_barh([(0, 28)], (1.05, 0.8), facecolors=PALETTE["teal"], alpha=0.82)
    ax2.broken_barh([(28, 27)], (1.05, 0.8), facecolors=PALETTE["light_gray"], alpha=0.75)
    ax2.broken_barh([(0, 55)], (0.05, 0.8), facecolors=PALETTE["light_gray"], alpha=0.75)

    ax2.text(17.5, 2.45, "Bull Core\n100% | 100%", color="white",
             ha="center", va="center", fontsize=7.6, fontweight="bold")
    ax2.text(45.0, 2.45, "Vol Breaker\nCash (0%)", color=PALETTE["slate"],
             ha="center", va="center", fontsize=7.4)
    ax2.text(14.0, 1.45, "Recovery\n100% | 50%", color="white",
             ha="center", va="center", fontsize=7.4, fontweight="bold")
    ax2.text(41.5, 1.45, "Too Volatile\nCash (0%)", color=PALETTE["slate"],
             ha="center", va="center", fontsize=7.4)
    ax2.text(27.5, 0.45, "Neither price test passes: cash",
             color=PALETTE["slate"], ha="center", va="center", fontsize=7.4)

    ax2.axvline(28.0, ymin=0.35, ymax=0.64, color=PALETTE["teal"], lw=0.9, ls="--")
    ax2.axvline(35.0, ymin=0.69, ymax=0.95, color=PALETTE["amber"], lw=0.9, ls="--")
    ax2.set_xlim(0, 55)
    ax2.set_ylim(-0.05, 3.0)
    ax2.set_yticks([0.45, 1.45, 2.45])
    ax2.set_yticklabels(["Other\nstates",
                         r"$>\max(\mathrm{SMA}_{50},$" + "\n" + r"$\mathrm{SMA}_{20})$" + "\n" + r"($\leq\mathrm{SMA}_{200}$)",
                         r"$>\mathrm{SMA}_{200}$"])
    ax2.set_xlabel(r"QQQ 20-day annualized vol $\sigma_{20}$ (%)")
    ax2.set_title("(b) F6 / F8 sleeve allocation map")

    save_figure(fig, "fig_vol_decay_and_signal", png_dir, pdf_dir)


def build_empirical_audit_figure(png_dir: Path, pdf_dir: Path) -> None:
    """Fig 2: Real 10y 2x vs 3x (100% Sleeve) & Multi-Regime Risk Profile (27y DD + MC)."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.1, 3.15), constrained_layout=True)

    # Panel A: 10y real EU products (2016-12-19..2026-12-23, 100% sleeve, EUR after DE tax + 15bps)
    labels_a = [
        "F6 3x (QQQ3.MI Open)",
        "F6 3x (QQQ3.MI Close)",
        "F6 2x (LQQ.PA Open)",
        "F6 2x (LQQ.PA Close)",
        "B&H 3x (QQQ3.MI)",
        "B&H 2x (LQQ.PA)",
        "1x NDX (SXRV.DE)",
        "All-World (VWRL.AS)",
    ]
    cagr_a = [34.64, 32.93, 29.06, 27.31, 31.20, 27.69, 17.10, 9.84]
    dd_a = [-42.3, -50.4, -31.8, -31.7, -80.3, -61.2, -31.3, -33.3]
    cols_a = [
        PALETTE["navy"], PALETTE["navy"],
        PALETTE["teal"], PALETTE["teal"],
        PALETTE["slate"], PALETTE["slate"],
        PALETTE["amber"], PALETTE["light_gray"],
    ]

    y_pos = np.arange(len(labels_a))
    bars = ax1.barh(y_pos, cagr_a, color=cols_a, height=0.62)
    ax1.set_yticks(y_pos)
    ax1.set_yticklabels(labels_a, fontsize=7.4)
    ax1.invert_yaxis()
    ax1.set_xlim(0, 48.0)
    ax1.set_xlabel("10y net EUR CAGR after German tax (%)")
    ax1.set_title("(a) 10y real EU sleeve (2016–2026)")
    ax1.grid(True, axis="x")
    for bar, c, dd in zip(bars, cagr_a, dd_a):
        ax1.text(c + 0.7, bar.get_y() + bar.get_height() / 2,
                 f"{c:.1f}% ({dd:.0f}%)", va="center", fontsize=6.7, color=PALETTE["slate"])

    # Panel B: Grouped comparison of tail risk & multi-decade metrics (100% sleeve)
    metrics = ["10y Sharpe\n(x100)", "10y Calmar\n(x100)", "Full |DD|\n(%)", "MC |DD|\n>50% (%)"]
    v3x = [86.0, 82.0, 71.9, 89.8]
    v2x = [96.0, 91.0, 43.0, 35.8]
    v1x = [95.0, 55.0, 83.3, 5.6]

    x = np.arange(len(metrics))
    w = 0.25
    ax2.bar(x - w, v3x, width=w, color=PALETTE["navy"], label="F6 3x")
    ax2.bar(x, v2x, width=w, color=PALETTE["teal"], label="F6 2x")
    ax2.bar(x + w, v1x, width=w, color=PALETTE["amber"], label="1x NDX B&H")

    ax2.set_xticks(x)
    ax2.set_xticklabels(metrics, fontsize=7.3)
    ax2.set_yticks([0, 20, 40, 60, 80, 100])
    ax2.set_ylim(0, 128)
    ax2.set_ylabel("Metric value (see labels)")
    ax2.set_title("(b) Risk-adjusted & tail comparison")
    ax2.grid(True, axis="y")
    ax2.legend(frameon=False, loc="upper center", bbox_to_anchor=(0.5, 1.01),
               ncol=3, fontsize=6.6, columnspacing=0.75, handlelength=1.2)

    for idx in range(len(metrics)):
        ax2.text(x[idx] - w, v3x[idx] + 2, f"{v3x[idx]:.0f}", ha="center", fontsize=6.4, color=PALETTE["navy"])
        ax2.text(x[idx], v2x[idx] + 2, f"{v2x[idx]:.0f}", ha="center", fontsize=6.4, color=PALETTE["teal"])
        ax2.text(x[idx] + w, v1x[idx] + 2, f"{v1x[idx]:.0f}", ha="center", fontsize=6.4, color=PALETTE["amber"])

    save_figure(fig, "fig_empirical_audit", png_dir, pdf_dir)


def build_intraday_decay_figure(png_dir: Path, pdf_dir: Path) -> None:
    """Fig 3: 5-year 1-minute US RTH + Milan overlap check-frequency decay (100% sleeve)."""
    fig, ax = plt.subplots(figsize=(5.8, 3.0), constrained_layout=True)

    labels = [
        "Pre-close check → next minute",
        "US close → next US open",
        "US close → next Milan 16:00",
        "Every 15m, exits only",
        "US session every 60m",
        "US session every 30m",
        "US session every 15m",
        "US session every 5m",
        "Milan overlap every 15m",
    ]
    end_k = [482.4, 454.542, 443.2, 470.2, 443.9, 433.1, 426.3, 362.3, 307.7]
    rts = [15, 14, 14, 20, 27, 38, 51, 98, 34]
    dds = [-46.1, -44.8, -44.0, -46.6, -48.1, -47.9, -49.2, -51.1, -52.5]
    cols = [
        PALETTE["navy"], PALETTE["navy"], PALETTE["teal"],
        PALETTE["teal"], PALETTE["amber"], PALETTE["amber"], PALETTE["amber"],
        PALETTE["vermilion"], PALETTE["vermilion"],
    ]

    y = np.arange(len(labels))
    bars = ax.barh(y, end_k, color=cols, height=0.62)
    ax.set_yticks(y)
    ax.set_yticklabels(labels, fontsize=7.7)
    ax.invert_yaxis()
    ax.set_xlim(0, 715)
    ax.set_xlabel("Terminal wealth (EUR thousands, tax model and 15 bps per side)")
    ax.set_title("US proxy (1,269 US sessions, 2021-06 to 2026-07)")
    ax.grid(True, axis="x")
    for bar, v, rt, dd in zip(bars, end_k, rts, dds):
        ax.text(v + 7, bar.get_y() + bar.get_height() / 2,
                f"€{v:.1f}k  ({rt} RT | DD {dd:.1f}%)", va="center", fontsize=7.0, color=PALETTE["slate"])

    save_figure(fig, "fig_intraday_decay", png_dir, pdf_dir)


def build_sector_comparison(png_dir: Path, pdf_dir: Path) -> None:
    """Plot frozen account outputs. The two panels have separate sample clocks."""
    data = png_dir / "data"
    paths = np.genfromtxt(data / "sector_liquidation.csv", names=True, delimiter=",",
                          dtype=None, encoding="utf-8")
    windows = np.genfromtxt(data / "sector_decades.csv", names=True, delimiter=",")
    dates = paths["date"].astype("datetime64[D]")
    if not (len(paths) == 122 and np.all(dates[1:] > dates[:-1])
            and np.array_equal(windows["start_year"], np.arange(2000, 2017))):
        raise ValueError("Check dates in the exported F6 comparison")
    fig, (left, right) = plt.subplots(1, 2, figsize=(6.0, 2.45), constrained_layout=True,
                                    gridspec_kw={"width_ratios": [1.12, 1]})
    for key, name, color, style in [("QQQ", "Nasdaq-100", "navy", "-"),
                                    ("Top3", "Three sectors", "vermilion", "--")]:
        left.plot(dates, paths[key] / 1000, label=name, lw=1.45, ls=style, color=PALETTE[color])
    left.set_title("(a) Liquidation value (EUR thousands)")
    left.set_yticks([0, 30, 60, 90, 120])
    left.set_ylim(0, 132)
    years = np.arange(2016, 2027, 2)
    left.set_xticks(np.array([f"{y}-12-31" for y in years], dtype="datetime64[D]"), years)
    left.legend(loc="upper left", frameon=False)
    diff = windows["QQQ_CAGR"] - windows["Top3_CAGR"]
    x = windows["start_year"]
    right.bar(x, diff, width=.74, color=np.where(diff > 0, PALETTE["navy"], PALETTE["vermilion"]))
    right.axhline(0, color=PALETTE["slate"], lw=.6)
    right.set(xticks=x[::4], yticks=[0, 5, 10, 15, 20], ylim=(-2, 24),
              xlabel="First year of ten-year window")
    right.set_title("(b) Nasdaq CAGR minus sector CAGR")
    right.text(.03, .97, "Percentage points", fontsize=8, transform=right.transAxes, va="top")
    low = np.argmin(diff)
    right.annotate(f"{diff[low]:.2f}".replace("-", "−"), (x[low], diff[low]),
                   (x[low] - .2, 5.3), fontsize=8,
                   ha="center", color=PALETTE["vermilion"],
                   arrowprops=dict(arrowstyle="->", color=PALETTE["vermilion"], lw=.65))
    for ax in (left, right):
        ax.set_axisbelow(True)
        ax.grid(axis="y")
    save_figure(fig, "fig_sector_comparison", png_dir, pdf_dir)


def main() -> None:
    configure_style()
    png_dir = Path(__file__).resolve().parent
    pdf_dir = png_dir.parent / "latex" / "figures"
    build_vol_decay_and_signal_figure(png_dir, pdf_dir)
    build_empirical_audit_figure(png_dir, pdf_dir)
    build_intraday_decay_figure(png_dir, pdf_dir)
    build_sector_comparison(png_dir, pdf_dir)
    print("Generated 4 figures for leveraged-trend-vol-cap (2x & 3x).")


if __name__ == "__main__":
    main()
