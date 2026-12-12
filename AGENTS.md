# Math Papers

Standalone repository for Peter Hense's original Lean 4 formalizations and publication-grade scientific papers, built on top of `PaperLib` (`google-deepmind/formal-papers`) and Mathlib (`v4.36.0`).

## Scope & Hard Rails

- **Research standard.** For every new paper or substantive mathematical revision, use [paper-research](.claude/skills/paper-research/SKILL.md) before choosing a proof and again after the first complete proof. Seek an explanation of the underlying structure, especially an algebraic one. Check alternatives, hypotheses and prior work before settling on the contribution. The final mathematical review is separate from the prose review.
- **GitHub publication rule (on-demand folders):** Only completed, verified `<NN-slug>/` folders (Lean build green with zero `sorry`, `#print axioms` audited, dated Markdown paper, arXiv LaTeX sources, and compiled PDF) are committed and published to GitHub. Never commit empty or unstarted scaffold directories; create a new folder only when starting work on that item via `scripts/new_paper.sh <NN-slug> <LeanModuleName>`.
- **Per-paper folder layout:** Each project item lives in `<NN-slug>/` with:
  - `<NN-slug>/lean/` — standalone Lean 4 (`v4.36.0`) package;
  - `<NN-slug>/paper/<slug>.md` — publication-grade Markdown paper;
  - `<NN-slug>/paper/<slug>.pdf` — compiled PDF on the exact same directory level as `<slug>.md` (keep tracked in Git);
  - `<NN-slug>/paper/latex/main.tex` and `references.bib` — arXiv-formatted LaTeX source.
- **Dates, citations & AI-assistance disclosure:** Every Markdown paper and LaTeX manuscript (`\date{...}`) MUST carry an explicit date (`YYYY-MM-DD`), complete verified bibliographic sources, and a concise AI-assistance disclosure paragraph stating sole human authorship/responsibility, AI coding-agent assistance, and independent Lean 4 kernel (`v4.36.0`) / `#print axioms` verification. Never list AI tools as co-authors or invent citations.
- **Prose review:** Apply the Writing Method natural-prose policy while drafting. After writing, run a separate review of the complete manuscript for AI patterns, including headings, transitions and conclusions. Replace stock phrases with specific mathematical statements and check their scope against the Lean theorems. Keep Markdown and LaTeX in sync and check the rebuilt PDF before publication.
- **Formalization honesty:** Prove each conditional theorem (`RiemannHypothesis` or `GeneralizedRiemannHypothesis` as an explicit `Prop` hypothesis) using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Separately provide the unconditional corollary instantiating `PaperLib`'s canonical RH/GRH pillar, and report exact `#print axioms` output in the paper.
- **Portable Lean dependencies & cache hygiene:** Pin `FormalPapers` by git URL and verified commit revision (`5db6070952aefa02768874818dcfe51087ffacb2`) in `lakefile.toml` and `lake-manifest.json` so external contributors can run `lake build` directly. When a local shared `formal-papers` checkout is available at the pinned commit, `scripts/setup_lean_links.sh` symlinks `.lake/packages/{FormalPapers, ...}` without modifying the shared checkout. Run local Lean/Lake builds at normal priority (`nice 0`) and keep transient LaTeX/Lean outputs inside `.lake/` or temporary directories cleaned by `scripts/build_paper.sh`.
- **Optional remote Lean build worker (`lean-remote` MCP):** When the `lean-remote` MCP server is available in the agent session, call `lean_worker_status` first (`<3 s` probe) and prefer offloading Lean compiles (`lean_remote_build`, `lean_remote_check_file`, `lean_remote_job_start`) whenever `worker_online` is `true`. Never assume the remote worker is online; fall back cleanly to local `lake build` at normal priority (`nice 0`) whenever unavailable.
- **LaTeX & arXiv portability:** Keep all `.tex` files compatible with both local `tectonic` and arXiv's `pdflatex` (guard `inputenc`/`fontenc` with `\ifPDFTeX`; never use `fontspec` or XeTeX-only packages).
- **GitHub Markdown math compatibility:** In `.md` papers, never use `\operatorname{...}` (disallowed by GitHub MathJax; use `\mathrm{Re}`, `\mathrm{Im}`, `\text{...}`), format display equations as multi-line `$$\n...\n$$` blocks, avoid backslash-punctuation sequences (`\,`, `\!`, `\{`, `\}`, `\|`, `\ `) inside math (use `\lbrace`, `\rbrace`, `\lVert`, `\rVert`, `\quad`, or spaces), and never place `$` directly adjacent to `*` emphasis markers.

## Procedure Map

- **On-demand paper scaffolding:** `scripts/new_paper.sh <NN-slug> <LeanModuleName>`
- **Optional local Lean cache symlink setup:** `scripts/setup_lean_links.sh [formal-papers-dir]`
- **arXiv PDF build & template smoke check:** `scripts/build_paper.sh --test-template` or `scripts/build_paper.sh <paper-dir>`
- **Reusable templates:** `templates/arxiv/` (`arxiv.sty`, `main.tex`, `references.bib`, `paper.md`)
- **Project overview:** `README.md`
- **Ordered theorem backlog:** `BACKLOG.md`
- **Implemented capabilities:** `docs/FEATURES.md`
