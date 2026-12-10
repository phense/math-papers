# Paper Title

- **Author:** Peter Hense
- **Date:** YYYY-MM-DD
- **MSC 2020:** 11M26 (Primary); 68V20 (Secondary)
- **Lean 4 Module:** `<NN-slug>/lean/<LeanModule>.lean` (Toolchain: `leanprover/lean4:v4.36.0`)
- **PDF Edition:** [`<slug>.pdf`](<slug>.pdf) (built from [`latex/main.tex`](latex/main.tex))

## Abstract

Self-contained summary of the main theorem, its exact RH/GRH dependence, and its Lean 4 formalization.

## 1. Introduction

Historical context, motivation, and exact scope relative to Alpöge (2026) and the community Lean 4 verification.

## 2. Preliminaries

Definitions, notation, and foundational lemmas from Mathlib and PaperLib.

## 3. Main Results

Full statements and human-readable proofs of the conditional theorem and its unconditional corollary.

## 4. Lean 4 Formalization and Axiom Audit

Exact module structure, verified build command, and `#print axioms` output for both conditional (`propext`, `Classical.choice`, `Quot.sound`) and unconditional declarations.

### AI-Assistance Disclosure

The Lean 4 formalization, proof engineering, and manuscript drafting were carried out with assistance from AI coding agents under the human author's direction, review, and responsibility. In accordance with arXiv and formal-mathematics community standards, AI systems are not listed as co-authors; mathematical correctness rests on independent machine verification by the Lean 4 kernel (`v4.36.0`) with zero `sorry` and explicit `#print axioms` audits.

## References

1. Levent Alpöge (with Claude), *Remark* (Formal Lean 4 proof of the Riemann Hypothesis and Dirichlet GRH), November 2026, <https://alpo.ge/remark.pdf>.
2. Luke Sernau and leanprover-community, *riemann-hypothesis: Community Edition of the Lean 4 Formalization of RH and Dirichlet GRH*, November 2026, <https://github.com/leanprover-community/riemann-hypothesis>.
