# Math Papers

Machine-checked Lean 4 (`v4.36.0`) formalizations and arXiv-formatted scientific papers authored by Peter Hense, building on [Mathlib](https://github.com/leanprover-community/mathlib4) and `PaperLib` from [`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers).

**Repository policy:** Topic directories (`<NN-slug>/`) are added to GitHub **only once** their Lean 4 formalization, axiom audit, Markdown paper, arXiv LaTeX manuscript, and compiled PDF are complete and verified. Planned future papers are tracked in [`BACKLOG.md`](BACKLOG.md) without empty placeholder folders; infrastructure details are documented in [`docs/FEATURES.md`](docs/FEATURES.md).

## Ramified ideals, quadratic central values and Euler's idoneal numbers

[Paper 07](07-euler-idoneal-numbers/paper/euler-idoneal-numbers.md) ([PDF](07-euler-idoneal-numbers/paper/euler-idoneal-numbers.pdf)) proves that any addition to Euler's list of 65 idoneal numbers would force a real zero in $(11/12,1)$ for a fundamental discriminant $-4m$ with $m\ge34^4$. [QuasiList](07-euler-idoneal-numbers/lean/EulerIdonealNumbers/QuasiList.lean) combines a single binomial sum with the residue sieve below $34^4$. The Lean classification assumes this real interval is zero-free. Corollary 4 of the manuscript discharges that hypothesis using the [separately formalized $7/8$ theorem](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean#L18-L23).

[Theorem 3](07-euler-idoneal-numbers/lean/EulerIdonealNumbers/Results.lean) bounds the size of the principal genus using ramified primes and the central value of a quadratic Dirichlet $L$-function. If each genus contains one class and $q=|D|\ge10^{20}$, [Exceptional](07-euler-idoneal-numbers/lean/EulerIdonealNumbers/Exceptional.lean) gives a real zero with $(1-\beta)\log q<1/800$. Neither bound assumes a hypothesis on zeros.

For Euler's problem, nonnegativity at either $1/2$ or $0.53$ for each fundamental discriminant $-4m$ with $m>462$ suffices for the bound $n\le1848$. The [reflection argument](07-euler-idoneal-numbers/lean/EulerIdonealNumbers/Descent.lean) and [ideal theta identity](07-euler-idoneal-numbers/lean/EulerIdonealNumbers/Hecke.lean) require no search over discriminants. [CentralList](07-euler-idoneal-numbers/lean/EulerIdonealNumbers/CentralList.lean) combines the central sign condition with two checks through 1848 to classify all 65 entries. Dirichlet GRH implies this sign condition.

The split-prime proof also assumes Dirichlet GRH. For $n\ge34^4=1336336$ a weighted sum supplies an odd prime $p<\sqrt n$ at which $-n$ is a nonzero square. The proof uses character sum bounds from [Weinberger](https://github.com/senamakel/weinberger-grh/tree/5d3c42b16ab217a82fcfe74e75cd7ddc65ce7c66) and [Erdos985](https://github.com/senamakel/erdos-985/tree/9538edb73dc72c8fdc04b4e0df076c8930ee2fba). The Lean kernel checks the smaller integers by a search and a residue sieve.

In the [package](07-euler-idoneal-numbers/lean), build `EulerIdonealNumbers.Quasi`, `EulerIdonealNumbers.Exceptional` or `EulerIdonealNumbers.Analytic` for the analytic estimates alone. The default `lake build` also builds the separate GRH-free comparison below $10^8$ and the corollaries using PaperLib's GRH axiom. Run `lake env lean checks/AnalyticImports.lean` and `lake env lean checks/CentralImports.lean` to check the import boundaries. Follow with `lake env lean checks/Audit.lean` and `bash checks/replay.sh` to audit the axioms and replay the modules individually.

## Dirichlet GRH and abelian number fields

[Paper 06](06-abelian-erh/paper/abelian-erh.md) ([PDF](06-abelian-erh/paper/abelian-erh.pdf)) proves the equivalence of Dirichlet GRH and Dedekind RH for all finite abelian extensions of the rationals. Import `AbelianERH.Core` for the standard-axiom equivalences and conditional theorems. The four corollaries in `AbelianERH.Unconditional` use PaperLib's Dirichlet GRH axiom. To reproduce the [axiom audit](06-abelian-erh/lean/checks/Audit.lean), run `lake build` followed by `lake env lean checks/Audit.lean` in [the Lean package](06-abelian-erh/lean).

## Methodology & AI-Assistance Disclosure

The [research standard](.claude/skills/paper-research/SKILL.md) guides the choice of proof and the mathematical review after a first proof succeeds. We look for algebraic explanations, test weaker hypotheses and distinguish the contribution of the argument from that of the Lean formalization.

The Lean 4 formalizations, proof engineering, and manuscript drafts in this repository are produced with assistance from AI coding agents under the human author's direction, review, and sole responsibility. In accordance with arXiv and formal-mathematics community standards:

- AI systems are **not** listed as co-authors; all mathematical claims, citations, and editorial decisions remain the responsibility of the human author.
- Mathematical validity does not rest on AI output: every Lean 4 theorem is independently checked by the Lean 4 kernel (`v4.36.0`) with zero `sorry`, and each paper documents exact `#print axioms` output separating standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`) from any imported RH/GRH pillar.
- Each individual Markdown paper and arXiv LaTeX/PDF manuscript includes a matching **AI-Assistance Disclosure** section so provenance remains visible when papers are read outside this repository.

## Folder Layout

Each completed paper lives in a self-contained directory `<NN-slug>/`:

```text
<NN-slug>/
├── lean/
│   ├── <LeanModule>.lean       # Lean 4.36 formalization (0 sorry, audited axioms)
│   ├── lakefile.toml           # Portable FormalPapers git pin
│   ├── lake-manifest.json
│   └── lean-toolchain          # leanprover/lean4:v4.36.0
└── paper/
    ├── <slug>.md               # Scientific paper in Markdown (explicit date & sources)
    ├── <slug>.pdf              # Compiled PDF on the same level as <slug>.md
    └── latex/
        ├── main.tex            # arXiv-compatible LaTeX manuscript (explicit \date)
        └── references.bib      # Verified BibTeX bibliography
```

## Quick Start

1. **Build a paper's Lean 4 package** (requires Lean `v4.36.0` via `elan`):

   ```bash
   cd 01-lindelof-hypothesis/lean
   lake build
   ```

   *(Optional for maintainers with an existing local checkout of `formal-papers` pinned at `5db6070952aefa02768874818dcfe51087ffacb2`: run `./scripts/setup_lean_links.sh [/path/to/formal-papers]` to symlink `.lake/packages/*` to that checkout instead of fetching dependencies separately.)*

2. **Test or compile the arXiv LaTeX PDF** (requires `tectonic`):

   ```bash
   ./scripts/build_paper.sh --test-template
   ./scripts/build_paper.sh 01-lindelof-hypothesis
   ```

3. **Scaffold the next paper on demand** when starting work on a queued item:

   ```bash
   ./scripts/new_paper.sh <NN-slug> <LeanModuleName>
   ```

## License

Released under the [MIT License](LICENSE).
