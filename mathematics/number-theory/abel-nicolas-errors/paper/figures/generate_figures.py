#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = [
#   "matplotlib==3.10.8",
#   "numpy==2.3.5",
#   "mpmath==1.3.0",
# ]
# ///
# SPDX-License-Identifier: CC-BY-4.0
"""Plot the finite covariance sums in the lag theorem. Run with uv run.

Each ordinate in this numerical model has weight r^(-4) before normalization.
Pair the two signs and compute both the phases and the sums at 35 digits.
No zero location or assertion about the infinite series is certified here.
"""
from pathlib import Path

import matplotlib as mpl

mpl.use("Agg")
import matplotlib.pyplot as plt
from mpmath import mp
import numpy as np

HERE = Path(__file__).resolve().parent
BLUE = "#12488C"
RED = "#C84B31"
SLATE = "#4A5568"
N = 100
STEPS = 600


def modes():
    values = [mp.zetazero(j).imag for j in range(1, N + 1)]
    if not all(a < b for a, b in zip(values, values[1:])):
        raise ValueError("This numerical model requires distinct positive ordinates")
    return [(g, 1 / (g*g + mp.mpf("0.25"))) for g in values]


def curves(spectrum, left, right, *, zoom=False):
    """The sign of the sine corresponds to observing Y at u+h."""
    v = mp.fsum(2*d*d for _, d in spectrum)
    rows = []
    for i in range(STEPS + 1):
        h = (mp.mpf(left)*(STEPS-i) + mp.mpf(right)*i) / STEPS
        phases = [(g, d, mp.cos(g*h), mp.sin(g*h)) for g, d in spectrum]
        cross = mp.fsum(2*d*d*((1-d/2)*c + g*d*s) for g, d, c, s in phases) / v
        auto = mp.fsum(2*d*d*c for _, d, c, _ in phases) / v
        if zoom:
            rows.append((1000*h, 1000*(cross-1), 1000*(auto-1)))
        else:
            rows.append((h, cross, auto))
    # Convert only the final plotting coordinates to floating point.
    return np.array(rows, dtype=float).T


def main():
    mpl.rcParams.update({
        "text.usetex": False, "mathtext.fontset": "cm", "font.family": "serif",
        "font.serif": ["STIXGeneral", "DejaVu Serif"], "pdf.fonttype": 42,
        "font.size": 9.5, "axes.labelsize": 9.5, "axes.titlesize": 10,
        "xtick.labelsize": 8.5, "ytick.labelsize": 8.5, "legend.fontsize": 9,
        "axes.spines.top": False, "axes.spines.right": False,
        "axes.linewidth": 0.65, "axes.edgecolor": SLATE, "grid.linewidth": 0.45,
        "grid.alpha": 0.25, "axes.axisbelow": True, "axes.unicode_minus": True,
        "figure.facecolor": "white", "axes.facecolor": "white",
        "path.simplify": False,
    })
    mp.dps = 35
    spectrum = modes()
    wide = curves(spectrum, "-0.20", "0.20")
    detail = curves(spectrum, "-0.002", "0.006", zoom=True)
    mid = STEPS // 2
    zero = STEPS // 4
    if not np.allclose(wide[2], wide[2, ::-1], atol=1e-14, rtol=0):
        raise ValueError("The autocovariance should be even")
    if not (wide[2, mid] == 1 and detail[2, zero] == 0 and
            detail[1, zero-1] < detail[1, zero] < detail[1, zero+1]):
        raise ValueError("Check the covariance sign and the zero-lag normalization")
    print(f"Finite model, N={N}, C_N(0)/V_N={wide[1, mid]:.12f}")
    fig, axes = plt.subplots(1, 2, figsize=(6.0, 2.85))
    fig.subplots_adjust(left=0.098, right=0.978, bottom=0.18, top=0.77, wspace=0.35)
    for ax, (h, cross, auto) in zip(axes, (wide, detail)):
        ax.grid(True)
        ax.axvline(0, color=SLATE, alpha=0.55, linewidth=0.65)
        ax.plot(h, cross, color=BLUE, lw=1.5, label="Cross-correlation")
        ax.plot(h, auto, color=RED, lw=1.25, ls=(0, (4, 2)), label="Autocorrelation")
        ax.set_xlim(h[0], h[-1])
        ax.tick_params(width=0.65, length=3)
    a, b = axes
    a.set_title("Two signed zero sums", loc="left")
    a.set_ylabel("Correlation")
    a.set_xlabel(r"Lag $h$")
    a.set_xticks([-0.2, -0.1, 0, 0.1, 0.2])
    a.set_ylim(-1.04, 1.07)
    a.set_yticks([-1, -0.5, 0, 0.5, 1])
    b.set_title("Near zero lag", loc="left")
    b.set_xlabel(r"$10^3 h$")
    b.set_ylabel(r"$10^3$ (correlation $-\,1$)", labelpad=2)
    b.set_xticks([-2, 0, 2, 4, 6])
    b.set_ylim(top=0.32)
    b.plot([0], [detail[1, zero]], "o", ms=3.0, color=BLUE, zorder=4)
    b.plot([0], [0], "o", ms=3.0, color=RED, zorder=4)
    fig.legend(*a.get_legend_handles_labels(), loc="upper center", ncol=2,
               frameon=False, handlelength=2.8, bbox_to_anchor=(0.51, 1.01))
    pdf = HERE.parent / "latex" / "figures" / "lag.pdf"
    pdf.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(pdf, metadata={"Creator": "Peter Hense", "CreationDate": None})
    fig.savefig(HERE / "lag.png", dpi=300, facecolor="white", transparent=False)
    plt.close(fig)


if __name__ == "__main__":
    main()
