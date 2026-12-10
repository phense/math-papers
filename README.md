# Math Papers

Machine-checked Lean 4 (`v4.36.0`) formalizations and arXiv-formatted scientific papers authored by Peter Hense, building on [Mathlib](https://github.com/leanprover-community/mathlib4) and `PaperLib` from [`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers).

**Repository policy:** Topic directories (`<NN-slug>/`) are added to GitHub **only once** their Lean 4 formalization, axiom audit, Markdown paper, arXiv LaTeX manuscript, and compiled PDF are complete and verified. Planned future papers are tracked in [`BACKLOG.md`](BACKLOG.md) without empty placeholder folders.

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

## Published Papers & Planned Queue

| # | Status | Folder / Topic ID | Lean Module | Topic | Basis |
|---|---|---|---|---|---|
| 1 | ✅ | [01-lindelof-hypothesis](01-lindelof-hypothesis/) | [LindelofHypothesis](01-lindelof-hypothesis/lean/LindelofHypothesis.lean) | The Lindelöf Hypothesis ([MD](01-lindelof-hypothesis/paper/lindelof-hypothesis.md), [PDF](01-lindelof-hypothesis/paper/lindelof-hypothesis.pdf)) | RH ($\zeta$) |
| 2 | ⭕ | `02-von-koch-prime-error` | `VonKochPrimeError` | Sharp Prime-Counting Error Bounds (von Koch / Schoenfeld) | RH ($\zeta$) |
| 3 | ⭕ | `03-cramer-prime-gaps` | `CramerPrimeGaps` | Cramér Prime Gap Bounds & Short-Interval Primes | RH ($\zeta$) |
| 4 | ⭕ | `04-robin-lagarias-divisor-bounds` | `RobinLagariasDivisorBounds` | Robin & Lagarias Sum-of-Divisors Inequalities | RH ($\zeta$) |
| 5 | ⭕ | `05-mertens-farey-li` | `MertensFareyLi` | Mertens Function, Farey Sequences & Li's Criterion | RH ($\zeta$) |
| 6 | ⭕ | `06-abelian-erh` | `AbelianERH` | Extended Riemann Hypothesis for Cyclotomic & Abelian Number Fields | Dirichlet GRH |
| 7 | ⭕ | `07-euler-idoneal-numbers` | `EulerIdonealNumbers` | Completeness of Euler's 65 Idoneal Numbers (Weinberger 1973) | Dirichlet GRH |
| 8 | ⭕ | `08-deterministic-miller-rabin` | `DeterministicMillerRabin` | Deterministic Miller–Rabin Primality Test (Miller 1976 / Bach 1990) | Dirichlet GRH |
| 9 | ⭕ | `09-least-quadratic-nonresidue-tonelli-shanks` | `LeastQuadraticNonresidue` | Least Quadratic Non-Residue & Deterministic Tonelli–Shanks | Dirichlet GRH |
| 10 | ⭕ | `10-linnik-arithmetic-progressions` | `LinnikArithmeticProgressions` | Least Prime in Arithmetic Progressions (Linnik under GRH) | Dirichlet GRH |
| 11 | ⭕ | `11-littlewood-class-number-bounds` | `LittlewoodClassNumberBounds` | Effective Sharp Class Number Lower Bounds (Littlewood 1928) | Dirichlet GRH |
| 12 | ⭕ | `12-goldbach-exceptional-set-linnik` | `GoldbachExceptionalSet` | Goldbach Exceptional Set & Binary Goldbach–Linnik ($K = 7$) | Dirichlet GRH |

See [`BACKLOG.md`](BACKLOG.md) for detailed formalization scope and dependencies, and [`docs/FEATURES.md`](docs/FEATURES.md) for infrastructure details.

## License

Released under the [MIT License](LICENSE).
