#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11,<3.15"
# dependencies = ["matplotlib==3.10.8", "numpy==2.4.4"]
# ///
# SPDX-License-Identifier: CC-BY-4.0
"""Fourth-power distribution functions and the signed local profiles.

Use uv run generate_figures.py. The results are numerical illustrations.
Integer comparisons determine ranks at all grid points, including jumps.
"""

from __future__ import annotations

from fractions import Fraction
from math import gcd, pi
from pathlib import Path

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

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
            "path.simplify": False,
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


def totients(n: int) -> list[int]:
    phi = list(range(n + 1))
    for p in range(2, n + 1):
        if phi[p] == p:
            for k in range(p, n + 1, p):
                phi[k] -= phi[k] // p
    return phi


def count_and_jumps(n: int, positions: list[int], den: int, *, integrate: bool):
    """Sweep positive Farey fractions past the sorted grid j/den.

    Each entry gives the numerator of D, with denominator den, and the
    running sum of fifth-power jumps. Each jump is rounded down by less
    than 2**-64 before accumulation in an arbitrary-precision integer.
    """
    assert sorted(set(positions)) == positions and 0 <= positions[0] <= positions[-1] <= den
    count = sum(totients(n))
    a, b, c, d = 0, 1, 1, n
    rank, jumps = 0, 0
    data = {}
    for j in positions:
        while rank < count and c * den <= j * d:
            rank += 1
            if integrate:
                p = rank * d - count * c
                jumps += ((p**5 - (p - d)**5) << 64) // d**5
            k = (n + b) // d
            a, b, c, d = c, d, k * c - a, k * d - b
        data[j] = (rank * den - count * j, jumps)
    if positions[-1] == den:
        assert (rank, a, b) == (count, 1, 1)
    return data


def distribution(n: int, grid: list[int], den: int) -> np.ndarray:
    data = count_and_jumps(n, sorted({0, den, *grid}), den, integrate=True)
    total = data[den][1]
    result = []
    for j in grid:
        p, jumps = data[j]
        result.append((jumps * den**5 - (p**5 << 64)) / (total * den**5))
    assert min(result) >= 0 and max(result) <= 1
    assert np.min(np.diff(result)) > -1e-14
    return np.asarray(result)


def rational_steps(qmax: int) -> tuple[np.ndarray, np.ndarray]:
    """Renormalize the finite rational measure, splitting the endpoint."""
    atoms = [(Fraction(a, q), 1 / q**5) for q in range(2, qmax + 1)
             for a in range(1, q) if gcd(a, q) == 1]
    atoms.extend([(Fraction(0), 0.5), (Fraction(1), 0.5)])
    atoms.sort()
    x = np.array([float(a) for a, _ in atoms])
    y = np.cumsum([mass for _, mass in atoms])
    return x, y / y[-1]


def build_distribution(png_dir: Path, pdf_dir: Path) -> None:
    den = 1_000_000
    grid = sorted(set(range(100000, 900001, 100)) | set(range(494000, 506001, 5)))
    xs = np.asarray(grid) / den
    yn = [100 * distribution(n, grid, den) for n in (512, 2048)]
    xp, yp = rational_steps(200)
    fig, axes = plt.subplots(1, 2, width_ratios=(1.85, 1), figsize=(6.0, 2.85),
                             sharey=True, constrained_layout=True)
    for ax, left, right in zip(axes, (0.10, 0.498), (0.90, 0.502)):
        mask = (left <= xs) & (xs <= right)
        low = max(0, xp.searchsorted(left) - 1)
        high = min(len(xp), xp.searchsorted(right) + 2)
        ax.step(xp[low:high], 100 * yp[low:high], where="post", color=PALETTE["slate"],
                lw=1.6, alpha=0.8, label=r"Atoms, $q\leq 200$", zorder=1)
        ax.plot(xs[mask], yn[0][mask], lw=1.05, color=PALETTE["vermilion"], ls="--",
                label=r"$N=512$", zorder=2)
        ax.plot(xs[mask], yn[1][mask], lw=1.0, color=PALETTE["navy"],
                label=r"$N=2048$", zorder=3)
        ax.set_xlim(left, right)
        ax.set_ylim(47.45, 53.35)
        ax.set_xlabel(r"$x$")
        ax.grid(True)
    axes[0].set_ylabel(r"Cumulative mass (% of total)")
    axes[0].set_xticks([1/5, 1/4, 1/3, 1/2, 2/3, 3/4, 4/5],
                       [r"$1/5$", r"$1/4$", r"$1/3$", r"$1/2$", r"$2/3$", r"$3/4$", r"$4/5$"])
    axes[1].set_xticks([0.499, 0.5, 0.501], ["0.499", "0.500", "0.501"])
    axes[0].legend(loc="upper left", frameon=False, handlelength=2.2, labelspacing=0.25)
    axes[0].set_title("Interior fractions")
    axes[1].set_title(r"Near $1/2$")
    save_figure(fig, "interior-mass", png_dir, pdf_dir)


def profile(t: np.ndarray) -> np.ndarray:
    phi = totients(int(t.max()))
    answer = -3 * t / pi**2
    for m in range(1, len(phi)):
        active = t >= m
        answer[active] += phi[m] * (1/m - 1/t[active])
    return answer


def build_sides(png_dir: Path, pdf_dir: Path) -> None:
    n, q, a, step = 4096, 4, 1, 400
    den = q * n * step
    origin = a * n * step
    data = count_and_jumps(n, list(range(origin-6*step, origin+6*step+1)), den, integrate=False)
    grid = list(range(6 * step + 1))
    u = np.array([q * data[origin+j][0] / (den*n) for j in grid])
    v = np.array([-q * data[origin-j][0] / (den*n) for j in grid])
    assert u[0] == -v[0] == -36 / 4096
    t = np.asarray(grid) / step
    ref = profile(t)
    fig, (top, lower) = plt.subplots(2, 1, sharex=True, figsize=(6, 3.65),
                                    height_ratios=(1.6, 1), constrained_layout=True)
    for ax in (top, lower):
        ax.axhline(0, color=PALETTE["slate"], lw=0.55, alpha=0.7)
        ax.set_xlim(0, 6)
        ax.grid(True)
    top.plot(t, u, color=PALETTE["navy"], lw=0.9, label=r"$q u$")
    top.plot(t, v, color=PALETTE["vermilion"], lw=0.95, ls="--", label=r"$q v$")
    top.plot(t, ref, color=PALETTE["slate"], lw=0.9, ls=":", label=r"$F(t)$")
    top.set_ylim(-0.334, 0.047)
    top.set_ylabel("Signed height")
    top.legend(frameon=False, loc="lower right", ncol=3, handlelength=2.1, columnspacing=1.4)
    lower.plot(t, u-ref, color=PALETTE["navy"], lw=0.65)
    lower.plot(t, v-ref, color=PALETTE["vermilion"], lw=0.65, ls="--")
    lower.plot(t, (u+v)/2-ref, color=PALETTE["teal"], lw=0.9, label=r"$q(u+v)/2-F(t)$")
    lower.set_ylabel(r"Error from $F(t)$")
    lower.set_ylim(-0.016, 0.021)
    lower.set_yticks([-0.01, 0, 0.01, 0.02])
    lower.legend(frameon=False, loc="upper right", borderaxespad=0.1)
    lower.set_xlabel(r"Rescaled distance $t=qN\,|x-a/q|$")
    save_figure(fig, "opposite-sides", png_dir, pdf_dir)


if __name__ == "__main__":
    configure_style()
    png = Path(__file__).resolve().parent
    pdf = png.parent / "latex" / "figures"
    build_distribution(png, pdf)
    build_sides(png, pdf)
