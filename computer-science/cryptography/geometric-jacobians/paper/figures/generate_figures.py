# /// script
# requires-python = ">=3.11"
# dependencies = ["matplotlib==3.10.8","numpy==2.3.5","sympy==1.14.0"]
# ///
"""Exact intersection examples and sampled drawings. CC-BY-4.0."""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import sympy as sp

out = Path(__file__).resolve().parent
navy, red, green, grey = "#12488C", "#C84B31", "#1B7F79", "#4A5568"
plt.rcParams.update({"mathtext.fontset": "cm", "font.family": "serif",
                     "font.size": 10, "pdf.fonttype": 42,
                     "axes.spines.top": False, "axes.spines.right": False})


def save(name, close=True):
    plt.savefig(out / (name + ".png"), dpi=300, facecolor="white")
    plt.savefig(out.parent / "latex" / "figures" / (name + ".pdf"),
                metadata={"CreationDate": None, "Creator": "math-papers"})
    if close:
        plt.close()


x = sp.Symbol("x")
cubic = x**3 + x**2/2 - 5*x + 1
cases = [
    ("six", cubic, [-3, -1, 1, 3], [-2, 2]),
    ("touch", cubic, [-1, -1, 1, 1], [-2, 2]),
    ("five", x**2 - 2, [-2, -1, 1, 2], [0]),
    ("hidden", cubic, [-2, -1, 1, 2], []),
]
for name, L, given, rest in cases:
    factor = sp.prod(x-a for a in given+rest)
    if name == "hidden":
        factor *= x**2 + 1
    f = sp.Poly(L**2 + (1 if name == "five" else -1)*factor, x)
    assert f.degree() == 5 and f.is_sqf and f.LC() == 1
    print(name, f.as_expr())
    fig, ax = plt.subplots(figsize=(6, 3.65), layout="constrained")
    r = max(map(abs, given + rest)) + .35
    grid = np.linspace(-r, r, 6001)
    # Both branches must meet at the same sample, even if evaluating
    # a rounded root gives a slightly negative value.
    roots = [float(t) for t in f.real_roots() if -r <= t <= r]
    grid = np.union1d(grid, roots)
    values = sp.lambdify(x, f.as_expr())(grid)
    values[np.searchsorted(grid, roots)] = 0.0
    y = np.sqrt(np.where(values >= 0, values, np.nan))
    fun = sp.lambdify(x, L)
    ax.plot(grid, y, color=navy, label="$C$")
    ax.plot(grid, -y, color=navy)
    ax.plot(grid, fun(grid), "--", color=red, label="$L$")
    ax.scatter(given, fun(np.array(given)), marker="o", c=grey,
               label="prescribed", zorder=4)
    if rest:
        yy = fun(np.array(rest))
        ax.scatter(rest, yy, marker="s", c=red, label="residual", zorder=5)
        ax.scatter(rest, -yy, marker="D", c=green, label="sum", zorder=5)
        for t, b in zip(rest, yy):
            ax.plot([t,t], [-b,b], ":", color=green)
    ax.set(xlabel="$x$", ylabel="$y$", xlim=(-r,r))
    ax.legend(ncol=5, frameon=False, loc="lower center",
              bbox_to_anchor=(.5, 1), fontsize=9)
    ax.grid(alpha=.22)
    save(name, close=False)
    handles, _ = ax.get_legend_handles_labels()
    german = ["$C$", "$L$", "vorgegeben", "Restpunkte", "Summe"]
    ax.legend(handles, german[:len(handles)], ncol=5, frameon=False,
              loc="lower center", bbox_to_anchor=(.5, 1), fontsize=9)
    save(name + "-de")

fig, axes = plt.subplots(1, 2, figsize=(6, 3.25), layout="constrained")
for ax, p, a, b in zip(axes, [3,5], [2,-1], [1,0]):
    F = range(p)
    pts = [(i,j) for i in F for j in F if (j*j-i**5-a*i-b)%p == 0]
    ax.scatter(*zip(*pts), c=navy, s=60, zorder=3)
    ax.set(xlim=(-.5,p-.5),ylim=(-.5,p-.5),xticks=list(F),yticks=list(F),
           aspect="equal", xlabel="$x$", ylabel="$y$",
           title=rf"$p={p}$")
    ax.grid(alpha=.25)
save("finite")
