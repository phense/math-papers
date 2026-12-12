# Math Papers

Machine-checked Lean 4 (`v4.36.0`) formalizations and arXiv-formatted scientific papers authored by Peter Hense, building on [Mathlib](https://github.com/leanprover-community/mathlib4) and `PaperLib` from [`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers).

**Repository policy:** Topic directories (`<NN-slug>/`) are added to GitHub **only once** their Lean 4 formalization, axiom audit, Markdown paper, arXiv LaTeX manuscript, and compiled PDF are complete and verified. Planned future papers are tracked in [`BACKLOG.md`](BACKLOG.md) without empty placeholder folders; infrastructure details are documented in [`docs/FEATURES.md`](docs/FEATURES.md).

## Euler's 65 idoneal numbers

[Paper 07](07-euler-idoneal-numbers/paper/euler-idoneal-numbers.md) ([PDF](07-euler-idoneal-numbers/paper/euler-idoneal-numbers.pdf)) proves the completeness of Euler's list under Dirichlet GRH for both the Picard group and the ternary representation criteria. Theorem 3 rules out $n>1848$ without enumerating discriminants. It only needs nonnegativity of the relevant quadratic central values. Its proof uses a theta integral and convexity in the logarithms of ramified primes. The [reflection argument](07-euler-idoneal-numbers/lean/EulerIdonealNumbers/Descent.lean) reduces a possible counterexample to a fundamental discriminant. [Lean](07-euler-idoneal-numbers/lean/EulerIdonealNumbers/Theta.lean) proves that such a counterexample forces a positive truncated theta sum. Its comparison with the central value is proved in Section 3.1 of the paper and remains an explicit hypothesis in Lean.

The fully formalized proof uses a different argument. For $n\ge34^4=1336336$ a weighted sum supplies an odd prime $p<\sqrt n$ at which $-n$ is a nonzero square. The proof uses character sum bounds from [Weinberger](https://github.com/senamakel/weinberger-grh/tree/5d3c42b16ab217a82fcfe74e75cd7ddc65ce7c66) and [Erdos985](https://github.com/senamakel/erdos-985/tree/9538edb73dc72c8fdc04b4e0df076c8930ee2fba). The Lean kernel checks the smaller integers by a search and a residue sieve.

In the [package](07-euler-idoneal-numbers/lean), run `lake build EulerIdonealNumbers.Theta` for the central-value argument with its comparison hypothesis, `lake build EulerIdonealNumbers.Analytic` for the split-prime exclusion alone or `lake build EulerIdonealNumbers.Core` for the full conditional proof. Run `lake env lean checks/AnalyticImports.lean` to check that neither argument imports a range search or the GRH axiom. The default `lake build` also builds the separate GRH-free comparison below $10^8$ and the corollaries using PaperLib's GRH axiom. Follow it with `lake env lean checks/Audit.lean` and `bash checks/replay.sh` to audit the axioms and replay the modules individually.

## Dirichlet GRH and abelian number fields

[Paper 06](06-abelian-erh/paper/abelian-erh.md) ([PDF](06-abelian-erh/paper/abelian-erh.pdf)) proves the equivalence of Dirichlet GRH and Dedekind RH for all finite abelian extensions of the rationals. Import `AbelianERH.Core` for the standard-axiom equivalences and conditional theorems. The four corollaries in `AbelianERH.Unconditional` use PaperLib's Dirichlet GRH axiom. To reproduce the [axiom audit](06-abelian-erh/lean/checks/Audit.lean), run `lake build` followed by `lake env lean checks/Audit.lean` in [the Lean package](06-abelian-erh/lean).

## Methodology & AI-Assistance Disclosure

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
