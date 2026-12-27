#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11,<3.15"
# dependencies = ["matplotlib==3.10.8", "numpy==2.4.4"]
# ///
# SPDX-License-Identifier: CC-BY-4.0
"""Plot the signed cutoff and the two analytic sampling bounds.

Run with uv run generate_figures.py. The checks here test only the
numerical evaluations. The Lean package proves the inequalities.
"""
from pathlib import Path

import matplotlib as mpl
import numpy as np

mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator, LogFormatterMathtext, NullLocator

HERE = Path(__file__).resolve().parent
VECTOR = HERE.parent / "latex" / "figures"
NAVY, RED, TEAL, SLATE = "#12488C", "#C84B31", "#1B7F79", "#4A5568"


def style():
    mpl.rcParams.update({
        "text.usetex": False,
        "mathtext.fontset": "cm",
        "font.family": "serif",
        "font.serif": ["STIXGeneral", "DejaVu Serif"],
        "font.size": 9.5,
        "axes.labelsize": 9.5,
        "axes.titlesize": 10,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.edgecolor": SLATE,
        "axes.linewidth": 0.65,
        "axes.axisbelow": True,
        "axes.grid": True,
        "grid.linewidth": 0.4,
        "grid.alpha": 0.25,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "xtick.major.width": 0.65,
        "ytick.major.width": 0.65,
        "legend.frameon": False,
        "legend.fontsize": 8.5,
        "figure.facecolor": "white",
        "axes.facecolor": "white",
        "pdf.fonttype": 42,
        "savefig.dpi": 300,
    })


def save(fig, name):
    VECTOR.mkdir(parents=True, exist_ok=True)
    fig.savefig(VECTOR / f"{name}.pdf",
                metadata={"Creator": "math-papers", "CreationDate": None})
    fig.savefig(HERE / f"{name}.png", dpi=300, facecolor="white", transparent=False)
    plt.close(fig)


def signed_profile(s):
    """Compute 2 pi k_1(2 pi s) with the limits at zero and one."""
    out = np.empty_like(s, dtype=float)
    left = s < 0.5
    out[left] = s[left] * (np.sinc(s[left]) / (1 - s[left])) ** 2
    out[~left] = np.sinc(s[~left] - 1) ** 2 / s[~left]
    return out


def multiplier(t):
    """Transform at nonnegative angular frequencies, extended by zero."""
    phase = np.exp(1j * np.pi * t)
    # sin(pi*t) = sin(pi*(1-t)) near the upper edge.
    sinc = np.sinc(1 - t)
    return np.where(t < 1, (1 - t) * phase * (phase + sinc), 0j)


def kernel():
    s = np.linspace(-2, 3, 2501)
    t = np.linspace(0, 1.25, 1251)
    f, z = signed_profile(s), multiplier(t)
    np.testing.assert_allclose(signed_profile(np.array([0., 1.])), [0, 1])
    np.testing.assert_allclose(multiplier(np.array([0., 0.5, 1.])),
                               [1., -0.5 + 1j / np.pi, 0.], atol=1e-14)
    assert np.all(s * f >= 0) and np.max(np.abs(z)) <= 1 + 1e-14
    fig, (a, b) = plt.subplots(1, 2, figsize=(6.0, 2.44), constrained_layout=True)
    a.plot(s, f, lw=1.5, color=NAVY)
    a.fill_between(s, f, where=(s < 0), color=RED, alpha=0.28, interpolate=True)
    a.axhline(0, color=SLATE, lw=0.6)
    a.set(xlim=(-2, 3), ylim=(-0.31, 1.20), xlabel=r"$s=y/(2\pi)$",
          title=r"$2\pi\,k_1(2\pi s)$")
    a.set_xticks(np.arange(-2, 4))
    a.set_yticks([-0.25, 0, 0.25, 0.5, 0.75, 1])
    b.axhline(0, color=SLATE, lw=0.6)
    b.axvline(1, ymax=0.68, color=SLATE, lw=0.8, ls=":")
    b.plot(t, np.abs(z), lw=1.6, color=NAVY, label="Modulus")
    b.plot(t, z.real, lw=1.2, color=RED, ls="--", label="Real part")
    b.set(xlim=(0, 1.25), ylim=(-0.61, 1.1), xlabel=r"Frequency $t$",
          title=r"$\widehat{k}_1(t)$")
    b.set_xticks([0, 0.25, 0.5, 0.75, 1, 1.25], ["0", "0.25", "0.5", "0.75", "1", "1.25"])
    b.set_yticks([-0.5, 0, 0.5, 1])
    b.legend(loc="upper right", borderaxespad=0.3)
    save(fig, "signed-cutoff")


def estimates():
    n = 32
    k = np.arange(n + 1)
    scaled = np.expm1(k * np.log1p(n) / n) / n
    np.testing.assert_allclose(scaled[[0, -1]], [0, 1], atol=2e-15)
    np.testing.assert_allclose(np.diff(scaled)[1:] / np.diff(scaled)[:-1],
                               np.exp(np.log1p(n) / n), rtol=2e-13)
    counts = np.unique(np.rint(np.logspace(0, 8, 401)).astype(int))
    uniform = np.sqrt(2 * np.pi / counts)
    geometric = np.maximum(2 * np.log1p(counts) * (2 + np.log(counts)), 2 * np.pi) / counts
    assert np.all(np.diff(geometric) < 0) and geometric[-1] < uniform[-1]
    fig, (a, b) = plt.subplots(1, 2, figsize=(6.0, 2.56), constrained_layout=True)
    a.plot(k / n, k / n, color=NAVY, lw=1.1, marker="o", ms=2.2, label="Uniform")
    a.plot(k / n, scaled, color=TEAL, lw=1.15, ls="--", marker="s", ms=2.3,
           label="Geometric")
    a.set(xlim=(-0.02, 1.03), ylim=(-0.02, 1.04), title=r"Relative nodes, $n=32$",
          xlabel=r"Index $k/n$", ylabel=r"$x_k/x_n$")
    ticks = [0, 0.25, 0.5, 0.75, 1]
    a.set_xticks(ticks, ["0", "0.25", "0.5", "0.75", "1"])
    a.set_yticks(ticks, ["0", "0.25", "0.5", "0.75", "1"])
    a.legend(loc="upper left", borderaxespad=0.2)
    b.loglog(counts, uniform, color=NAVY, lw=1.6, label="Uniform")
    b.loglog(counts, geometric, color=TEAL, lw=1.45, ls="--", label="Geometric")
    b.set(title="Absolute error bounds", xlabel=r"Observations $n$",
          xlim=(1, 1e8), ylim=(3e-6, 12))
    b.xaxis.set_major_locator(FixedLocator(10. ** np.arange(0, 9, 2)))
    b.yaxis.set_major_locator(FixedLocator(10. ** np.arange(-5, 2, 2)))
    for axis in (b.xaxis, b.yaxis):
        axis.set_major_formatter(LogFormatterMathtext())
        axis.set_minor_locator(NullLocator())
    b.legend(loc="lower left", borderaxespad=0.25)
    save(fig, "terminal-sampling")


if __name__ == "__main__":
    style()
    kernel()
    estimates()
