# Math Papers Features

Catalog of implemented repository infrastructure (`v0.1.0`). Updated whenever new infrastructure or verified paper modules land.

## Repository Layout, Licensing & Publication Policy

`math-papers` publishes Peter Hense's original Lean 4 formalizations and scientific manuscripts under the MIT License (`LICENSE`). Completed research topics live in self-contained `<NN-slug>/` directories containing a dedicated `lean/` package, a Markdown paper `<slug>.md` alongside its compiled `<slug>.pdf` under `paper/`, and arXiv-compatible LaTeX sources under `paper/latex/`. Repository governance (`AGENTS.md`, `CLAUDE.md`) and `.gitignore` exclude multi-GB Lean build directories (`.lake/`) and transient LaTeX outputs while tracking compiled PDFs alongside their Markdown counterparts. Unfinished queue entries remain documented in `BACKLOG.md` until ready and are scaffolded on demand via `scripts/new_paper.sh` so only finished papers are published to GitHub.

## Portable Lean 4.36 Harness & Optional Shared Cache

Each `<NN-slug>/lean/` package targets `leanprover/lean4:v4.36.0` (`lakefile.toml` with `autoImplicit = false`, `warn.sorry = true`, `warningAsError = true`) and pins `FormalPapers` (`https://github.com/google-deepmind/formal-papers.git`, commit `5db6070952aefa02768874818dcfe51087ffacb2`) in both `lakefile.toml` and `lake-manifest.json` so external readers can run `lake build` directly. Maintainers working alongside a local `formal-papers` checkout at the matching commit can run `scripts/setup_lean_links.sh` to symlink `.lake/packages/FormalPapers` and all 12 transitive dependency packages into that shared cache without duplicating clones or mutating the shared checkout.

## arXiv LaTeX, Markdown & AI-Disclosure Pipeline

Reusable templates in `templates/arxiv/` (`arxiv.sty`, `main.tex`, `references.bib`, `paper.md`) provide an arXiv-style preprint layout with `\ifPDFTeX` guards compatible with both `tectonic` and `pdflatex`, alongside a standard AI-assistance disclosure section anchoring human responsibility on Lean 4 kernel and `#print axioms` verification. The build helper `scripts/build_paper.sh` validates non-placeholder explicit `\date{...}` metadata, compiles in an isolated temporary directory removed automatically on exit, checks `%PDF-` magic bytes, and writes the final PDF atomically to `<NN-slug>/paper/<slug>.pdf` on the same level as `<slug>.md`.

## Paper #1 — The Lindelöf Hypothesis (`01-lindelof-hypothesis`)

`01-lindelof-hypothesis` provides an axiom-isolated Lean 4 formalization (`LindelofHypothesis.Core` strictly under `[propext, Classical.choice, Quot.sound]`, paired with `LindelofHypothesis.Unconditional` instantiating `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` across 14 theorems) proving unconditional Stirling/cosine lower bounds on $\chi(s)$, plane-wide non-decay and $\mu_\zeta(\sigma) \ge \max(0, \tfrac12 - \sigma)$, the three-way equivalence with `LindelofHypothesis`, exact $\mu_\zeta(\sigma) = \max(0, \tfrac12 - \sigma)$ under RH, Cauchy bounds for all $\zeta^{(n)}$, exact reciprocal growth exponent $\mu_{1/\zeta}(\sigma) = 0$ on $\sigma > \tfrac12$, Hardy $Z$-function, even moments, and $\zeta'/\zeta$ bounds. The accompanying dated (`2026-12-10`) Markdown manuscript, arXiv LaTeX sources (with explicit AI-assistance disclosure), and compiled PDF reside in `01-lindelof-hypothesis/paper/`.
