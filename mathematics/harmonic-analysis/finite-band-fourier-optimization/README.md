# One-Sided Fourier Optimization at Finite Bandwidth

Peter Hense (2026). *One-Sided Fourier Optimization at Finite Bandwidth*. Zenodo, version 1.0.0. [DOI 10.5281/zenodo.25672399](https://doi.org/10.5281/zenodo.25672399) · [All versions](https://doi.org/10.5281/zenodo.25672398) · [aiXiv 2612.11072](https://aixiv.online/abs/2612.11072)

[PDF](paper/finite-band-fourier-optimization.pdf) · [Read online](paper/finite-band-fourier-optimization.md) · [LaTeX sources](paper/latex/main.tex) · [Lean package](lean/FiniteBandFourierOptimization.lean) · [All papers](https://github.com/phense/published-papers)

Consider probability laws on the nonnegative half-line with a prescribed mean $a>0$. The full Fourier optimization problem has a minimizing density. If the integral stops at a finite frequency $T>0$, every optimizer is discrete. Its number of atoms lies between two absolute constant multiples of $1+aT$.

At a given cutoff, all optimizers have the same mass at zero and the same terminal Fourier modulus. Integrating these moduli over the cutoffs recovers the full minimum. The paper gives an explicit error bound of order $\log^2(n+1)/n$ for $n$ exact observations on a shifted geometric grid and a correction for observations from approximate minimizers.

## Verify the proof

Install Git and [elan](https://github.com/leanprover/elan). Run the following commands from this directory. The [toolchain](lean/lean-toolchain) selects Lean 4.36.0. The [manifest](lean/lake-manifest.json) pins all 13 external packages.

```sh
set -eu
cd lean
lake build
for check in Support Terminal Sampling Axioms Replay
do
  lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dwarn.sorry=true -DwarningAsError=true "checks/$check.lean"
done
```

| Result | Lean sources |
|---|---|
| Theorem 1. Support, concentration and endpoint data | [Support](lean/FiniteBandFourierOptimization/Support.lean) and [boundary checks](lean/checks/Support.lean) |
| Theorem 2. Diagonal reconstruction and tail bounds | [Reconstruction](lean/FiniteBandFourierOptimization/Reconstruction.lean) and [terminal checks](lean/checks/Terminal.lean) |
| Theorem 3. Sampling and stability | [Uniform grids](lean/FiniteBandFourierOptimization/Sampling.lean), [geometric grids](lean/FiniteBandFourierOptimization/Geometric.lean), [endpoint stability](lean/FiniteBandFourierOptimization/EndpointStability.lean) and [sampling checks](lean/checks/Sampling.lean) |

[Axioms.lean](lean/checks/Axioms.lean) prints 42 theorem types and their axiom lists. Each list contains exactly `[propext, Classical.choice, Quot.sound]`. [Replay.lean](lean/checks/Replay.lean) reconstructs 59,103 declarations in an empty Lean kernel at trust level zero and compares their types with the originals. Allow several minutes for this step. It writes the dependency counts for the 91 local modules to `.lake/IndependentModules.tsv`.

The three theorems are unconditional. [Section 9](paper/finite-band-fourier-optimization.md#9-formal-verification) explains how the formal proofs handle the two applications of the signed comparison and which calculations in the text and figures were checked separately.

## Reproduce the figures and PDF

The [figure generator](paper/figures/generate_figures.py) specifies its Python dependencies. With [uv](https://docs.astral.sh/uv/) and [Tectonic](https://tectonic-typesetting.github.io/) installed, run the following from the paper directory containing this README.

```sh
uv run paper/figures/generate_figures.py
(cd paper/latex && tectonic main.tex)
```

The typeset paper appears in `paper/latex/main.pdf`. The two vector figures needed for the build are included. With TeX Live, run pdfLaTeX, BibTeX and two further passes of pdfLaTeX on `main` in `paper/latex`.

## Authorship and license

Peter Hense is the sole author and takes responsibility for the mathematics, formal proofs and manuscript. AI coding agents assisted with the proofs, Lean formalization, figures and drafting.

The author's original manuscript, figures, scripts, documentation and Lean proofs are licensed under [CC BY 4.0](../../../LICENSE). The [source notes](lean/PROVENANCE.md) identify earlier arguments. External dependencies retain their own licenses.
