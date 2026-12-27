#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11,<3.15"
# dependencies = ["matplotlib==3.10.8", "numpy==2.4.4"]
# ///
# SPDX-License-Identifier: CC-BY-4.0
"""Draw the exact jumps of the order-five Farey discrepancy and their level intervals."""

from fractions import Fraction as F
from math import gcd
from pathlib import Path

import matplotlib as mpl
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

# Palette anchored to arxiv.sty's arxivlink (#12488C); colorblind- and grayscale-safe
# when paired with distinct line styles.
PALETTE = {
    "navy": "#12488C",
    "vermilion": "#C84B31",
    "teal": "#1B7F79",
    "amber": "#C98A1A",
    "slate": "#4A5568",
    "light_gray": "#CBD5E0",
}


def configure_style() -> None:
    """Apply arXiv-compatible serif/Computer-Modern styling without TeX Live.

    If using seaborn, either omit sns.set_theme() (passing ax=... and PALETTE
    directly to seaborn plotting functions) or call configure_style() after
    sns.set_theme() so serif typography, mathtext, and pdf.fonttype stay intact.
    """
    mpl.rcParams.update(
        {
            "text.usetex": False,
            "mathtext.fontset": "cm",
            "font.family": "serif",
            "font.serif": ["STIXGeneral", "DejaVu Serif", "Times New Roman"],
            "axes.unicode_minus": True,
            "font.size": 9.5,
            "axes.labelsize": 9.5,
            "axes.titlesize": 10.0,
            "xtick.labelsize": 8.5,
            "ytick.labelsize": 8.5,
            "legend.fontsize": 8.5,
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
    """Save deterministic vector PDF (LaTeX) and opaque 300 DPI PNG (Markdown)."""
    png_dir.mkdir(parents=True, exist_ok=True)
    pdf_dir.mkdir(parents=True, exist_ok=True)
    pdf_path = pdf_dir / f"{name}.pdf"
    png_path = png_dir / f"{name}.png"
    fig.savefig(
        pdf_path,
        metadata={"Creator": "Peter Hense", "CreationDate": None},
    )
    fig.savefig(
        png_path,
        dpi=300,
        facecolor="white",
        transparent=False,
    )
    plt.close(fig)


def draw() -> None:
    configure_style()
    n = 5
    ranks = sorted(F(a, q) for q in range(1, n + 1)
                   for a in range(1, q + 1) if gcd(a, q) == 1)
    size = len(ranks)
    high = [i - size * r for i, r in enumerate(ranks, 1)]
    low = [u - 1 for u in high]
    assert size == 10 and ranks[-1] == 1 and sum(high) == 0
    assert sum(u**2 for u in high) / size == F(49, 180)

    navy, red, gray = (PALETTE[k] for k in ("navy", "vermilion", "slate"))
    figure, (left, right) = plt.subplots(1, 2, sharey=True, figsize=(6.0, 2.50),
                                         gridspec_kw={"width_ratios": [1.32, 1]})
    figure.subplots_adjust(left=.072, right=.985, bottom=.32, top=.86, wspace=.10)
    for ax in (left, right):
        ax.set_ylim(-2.16, 1.17)
        ax.set_yticks([-2, -1, -.5, 0, 1],
                      [r"$-2$", r"$-1$", r"$-\frac{1}{2}$", r"$0$", r"$1$"])
        ax.tick_params(pad=2, length=2.3, color=gray)
        for side in ("left", "bottom"):
            ax.spines[side].set_color("#AAB3BD")
        ax.axhline(0, color=gray, lw=.55, alpha=.62)
        ax.axhline(-.5, color=gray, lw=.80, dashes=(4, 3))

    left.set_title(r"Discrepancy $D_5(x)$", pad=6)
    left.set_xlim(-.02, 1.02)
    left.set_xticks([0, .2, .4, .6, .8, 1],
                    [r"$0$", r"$1/5$", r"$2/5$", r"$3/5$", r"$4/5$", r"$1$"])
    left.set_xlabel(r"$x$", labelpad=2)
    left.plot([0], [0], "o", ms=3.0, color=navy)
    right.set_title(r"Unit jumps at $r_i$", pad=6)
    right.set_xlim(.38, size + .62)
    right.set_xticks(range(1, size+1), [f"${i}$" for i in range(1, size+1)])
    right.set_xlabel(r"Rank $i$", labelpad=2)
    figure.align_xlabels()
    x0, y0 = 0, 0
    for i, (x, y, v) in enumerate(zip(ranks, high, low, strict=True), 1):
        left.plot([x0, x], [y0, v], color=navy, lw=1.25, solid_capstyle="round")
        left.plot([x, x], [v, y], color=red, lw=.80, dashes=(1.2, 1.3))
        right.plot([i, i], [v, y], color=red, lw=1.45)
        for ax, pos in ((left, x), (right, i)):
            ax.plot([pos], [v], "o", mfc="white", mec=red, mew=.85, ms=3.6)
            ax.plot([pos], [y], "o", mfc=navy, mec=navy, ms=3.0)
        x0, y0 = x, y
    legend = [
        Line2D([], [], marker="o", color=navy, ls="none", ms=3.4, label=r"$D_5(r_i)=u_i$"),
        Line2D([], [], marker="o", mfc="white", color=red, ls="none", ms=3.8,
               label=r"$D_5(r_i^-)=u_i-1$"),
        Line2D([], [], color=gray, lw=.80, dashes=(4, 3), label=r"Mean $-1/2$"),
    ]
    figure.legend(handles=legend, loc="lower center", ncol=3, frameon=False,
                  handlelength=1.45, handletextpad=.45, borderaxespad=.40)
    directory = Path(__file__).resolve().parent
    save_figure(figure, "farey-jumps", directory, directory.parent / "latex" / "figures")


if __name__ == "__main__":
    draw()
