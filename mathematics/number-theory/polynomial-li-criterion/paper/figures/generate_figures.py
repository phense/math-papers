#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = [
#   "matplotlib==3.10.8",
#   "numpy==2.3.5",
# ]
# ///
# SPDX-License-Identifier: CC-BY-4.0
"""Plot the finite obstruction for m = 3 and R = 9/8. Run with uv run."""

from pathlib import Path

import matplotlib as mpl

mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import Circle
import numpy as np

NAVY = "#12488C"
RED = "#C84B31"
SLATE = "#4A5568"
GRAY = "#CBD5E0"

mpl.rcParams.update({
    "text.usetex": False,
    "mathtext.fontset": "cm",
    "font.family": "serif",
    "font.serif": ["STIXGeneral", "DejaVu Serif"],
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "axes.linewidth": 0.6,
    "axes.edgecolor": SLATE,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "xtick.major.width": 0.6,
    "ytick.major.width": 0.6,
    "pdf.fonttype": 42,
    "savefig.dpi": 300,
    "figure.facecolor": "white",
    "axes.facecolor": "white",
})


def main() -> None:
    m, radius = 3, 9 / 8
    phase = np.exp(2j * np.pi * (1 / (4 * m) + np.arange(m) / m))
    polygon = radius * phase
    outer = np.r_[polygon, polygon.conj()]
    inner = 1 / outer
    left, right = 1 / (1 - outer), 1 / (1 - inner)
    # Numerical consistency checks for the drawing. The proof uses all m and n.
    assert np.all((0 < left.real) & (left.real < 0.5))
    assert np.all(left.imag != 0) and np.allclose(right, 1 - left)
    assert np.allclose(phase ** (2 * m), -1)
    assert all(abs((np.r_[outer, inner] ** n).sum()) < 2e-11
               for n in range(1, 25) if n % m)

    fig, (aw, az) = plt.subplots(1, 2, figsize=(6.0, 3.35))
    fig.subplots_adjust(left=0.082, right=0.975, bottom=0.25, top=0.913, wspace=0.46)
    aw.set_title(r"Transformed points $w$", pad=6)
    az.set_title(r"Strip points $\rho=1/(1-w)$", pad=6)
    aw.set_aspect("equal", adjustable="box")
    aw.set(xlim=(-1.28, 1.28), ylim=(-1.28, 1.28),
           xticks=[-1, 0, 1], yticks=[-1, 0, 1],
           xlabel=r"$\mathrm{Re}\,w$", ylabel=r"$\mathrm{Im}\,w$")
    az.set(xlim=(0, 1), ylim=(-2, 2), xticks=[0, 0.5, 1], yticks=[-2, -1, 0, 1, 2],
           xticklabels=["0", r"$1/2$", "1"],
           xlabel=r"$\mathrm{Re}\,\rho$", ylabel=r"$\mathrm{Im}\,\rho$")
    for ax in (aw, az):
        ax.axhline(0, color=GRAY, lw=0.55)
        ax.tick_params(pad=2)
    aw.axvline(0, color=GRAY, lw=0.55)
    aw.add_patch(Circle((0, 0), 1, fill=False, lw=0.9, ec=SLATE, ls=(0, (3, 2))))
    az.axvline(0.5, color=SLATE, lw=0.9, ls=(0, (3, 2)))
    for triangle in (polygon, polygon.conj()):
        closed = np.r_[triangle, triangle[0]]
        aw.plot(closed.real, closed.imag, color=NAVY, alpha=0.44, lw=0.7)
    for z in left:
        az.plot([z.real, 1-z.real], [z.imag, z.imag], color=GRAY, lw=0.7, zorder=1)

    for ax, a, b in ((aw, outer, inner), (az, left, right)):
        ax.plot(a.real, a.imag, "o", ms=5.1, mfc=NAVY, mec="white", mew=0.6, zorder=4)
        ax.plot(b.real, b.imag, "D", ms=4.2, mfc="white", mec=RED, mew=1.05, zorder=4)

    handles = [
        Line2D([], [], color=NAVY, marker="o", ms=4.7, lw=0, label=r"$|w|=9/8$"),
        Line2D([], [], mec=RED, marker="D", mfc="white", ms=4.1, lw=0, label=r"$|w|=8/9$"),
        Line2D([], [], color=SLATE, lw=0.9, ls=(0, (3, 2)),
               label=r"$|w|=1\ \longleftrightarrow\ \mathrm{Re}\,\rho=1/2$"),
    ]
    fig.legend(handles=handles, loc="lower center", ncol=3, bbox_to_anchor=(0.5, 0.006),
               frameon=False, handletextpad=0.4, columnspacing=1.5, fontsize=9.0)
    png_dir = Path(__file__).resolve().parent
    pdf_dir = png_dir.parent / "latex" / "figures"
    pdf_dir.mkdir(parents=True, exist_ok=True)
    fig.savefig(pdf_dir / "polygon.pdf",
                metadata={"Creator": "research-projects", "CreationDate": None})
    fig.savefig(png_dir / "polygon.png", dpi=300, facecolor="white", transparent=False)
    plt.close(fig)


if __name__ == "__main__":
    main()
