# Math Papers Backlog

Ordered by stage and paper queue priority (items 2.1–2.5 cover RH ($\zeta$) consequences; item 2.6 establishes the Dirichlet-GRH $\to$ Abelian ERH bridge; items 2.7–2.12 cover downstream Dirichlet-GRH and quadratic/abelian applications).

## Legend

- `✅` Complete and verified
- `🔄` In progress
- `⭕` Open / awaiting execution

## Stage 1 — Repository Foundation, LaTeX Pipeline & Lean 4 Shared-Cache Harness

- ✅ **1.1 Project scaffold, portable Lean 4.36 harness & arXiv LaTeX pipeline (`v0.1.0`):** Initialized `math-papers` git repository (`main`), MIT `LICENSE`, `AGENTS.md`, `CLAUDE.md`, `.gitignore`, arXiv-compatible `templates/arxiv/{arxiv.sty,main.tex,references.bib,paper.md}` with AI-assistance disclosure, `scripts/build_paper.sh` (`tectonic 0.17.0`), `scripts/setup_lean_links.sh` (per-package symlinks for local shared cache with pinned `FormalPapers` commit guard), `scripts/new_paper.sh` (on-demand folder scaffolding so only completed papers are committed to GitHub), `README.md`, `BACKLOG.md`, and `docs/FEATURES.md`.

## Stage 2 — Formal Proofs & Scientific Papers (Ordered Queue)

- ✅ **2.1 `01-lindelof-hypothesis` — The Lindelöf Hypothesis [RH ($\zeta$)]:**
  - **Implemented (`2026-12-10`):** Separated standard-axiom `LindelofHypothesis.Core` (unconditional Stirling/cosine lower bound `exists_norm_chi_factor_ge`, plane-wide non-decay `not_hasVerticalLineOrder_riemannZeta_of_lt_max`, sharp `max 0 (1/2 - σ) ≤ lindelofMu riemannZeta σ`, three-way equivalence `lindelofHypothesis_iff_lindelofMu_eq_max`, and conditional RH consequences for exact `μ_ζ(σ)`, all higher derivatives `iteratedDeriv n riemannZeta`, exact reciprocal exponent `lindelofMu (fun s ↦ (riemannZeta s)⁻¹) σ = 0` on `σ > 1/2`, Hardy's `Z`-function, even moments, and `logDeriv riemannZeta`) from `LindelofHypothesis.Unconditional` instantiating `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`.
  - **Verification:** `lake build` passed (`8998 jobs`, 0 `sorry`, 0 warnings under `warningAsError = true`); `#print axioms` audited across all 19 public `Core` theorems (`[propext, Classical.choice, Quot.sound]`) and all 14 public `Unconditional` theorems (`[propext, Classical.choice, Quot.sound, PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx✝]`); compiled arXiv PDF `01-lindelof-hypothesis/paper/lindelof-hypothesis.pdf` (131,339 bytes, 8 pages) alongside `paper/lindelof-hypothesis.md`, `paper/latex/main.tex`, and `paper/latex/references.bib` (11 verified entries, dated `2026-12-10`, with AI-assistance disclosure).

- ✅ **2.2 `02-von-koch-prime-error` — Sharp Prime-Counting Error Bounds (von Koch / Schoenfeld) [RH ($\zeta$)]:**
  - **Implemented (`2026-12-11`):** Separated standard-axiom `VonKochPrimeError.Core` (21 public theorems: unconditional integration-by-parts identity `logIntegral_mul_log_sub_integral_eq`, bidirectional Abel summation transfers `theta_sub_self_eq_primeCounting_sub_logIntegral` and `primeCounting_sub_logIntegral_eq_theta_sub_self`, unconditional $\varepsilon$-power transfers `exists_abs_theta_sub_lt_rpow_of_psi` and `exists_abs_theta_sub_lt_rpow_of_primeCounting_sub_logIntegral`, sharp Schoenfeld $\frac{1}{8\pi}$ bounds with explicit $-\frac{1}{8}\sqrt{x}\log x$ secondary saving for both $\psi(x)$ and $\theta(x)$ at $x \ge e^{400}$, sharp eventual $\frac{1}{8\pi}$ bounds for $|\pi(\lfloor x \rfloor) - \mathrm{Li}(x)|$ and $|\pi(\lfloor x \rfloor) - \mathrm{li}(x)|$, 4 von Koch `IsBigO` wrappers, and 6 complete bidirectional characterizations of `RiemannHypothesis`) from `VonKochPrimeError.Unconditional` instantiating `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`.
  - **Verification:** `lake build` passed (`9242 jobs`, 0 `sorry`, 0 warnings under `warningAsError = true`); `#print axioms` audited across all 21 public `Core` theorems (`[propext, Classical.choice, Quot.sound]`) and all 14 public `Unconditional` theorems (`[propext, Classical.choice, Quot.sound, PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx✝]`); compiled arXiv PDF `02-von-koch-prime-error/paper/von-koch-prime-error.pdf` (155,509 bytes, 11 pages) alongside `paper/von-koch-prime-error.md`, `paper/latex/main.tex`, and `paper/latex/references.bib` (10 verified entries, dated `2026-12-11`, with AI-assistance disclosure).

- ⭕ **2.3 `03-cramer-prime-gaps` — Cramér Prime Gap Bounds & Short-Interval Primes [RH ($\zeta$)]:**
  - **Target:** Deduce existence of primes in short intervals $(x, x + C\sqrt{x}\log^2 x]$ (and refined Cramér 1920 $p_{n+1} - p_n = O(\sqrt{p_n}\log p_n)$) from von Koch / explicit formula under RH, plus unconditional instantiation.
  - **Existing `PaperLib` foundation:** `PaperLib.NumberTheory.RiemannHypothesis.VonKoch`, `PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes`, `PaperLib.NumberTheory.Prime.ShortIntervalGaps`, `PaperLib.NumberTheory.LSeries.RiemannHypothesis`.
  - **Remaining work:** Prove short-interval prime existence and gap theorem in `CramerPrimeGaps.lean`, audit axioms, and write dated Markdown + arXiv LaTeX + PDF.
  - **Resumes:** Run `./scripts/new_paper.sh 03-cramer-prime-gaps CramerPrimeGaps` and build in `03-cramer-prime-gaps/lean/`.

- ⭕ **2.4 `04-robin-lagarias-divisor-bounds` — Robin & Lagarias Sum-of-Divisors Inequalities [RH ($\zeta$)]:**
  - **Target:** Prove Robin's inequality $\sigma(n) < e^\gamma n \log\log n$ ($n > 5040$) and Lagarias's inequality $\sigma(n) \le H_n + e^{H_n}\log H_n$ ($n \ge 1$) from RH without unproved Robin axioms.
  - **Existing `PaperLib` foundation:** `PaperLib.NumberTheory.ArithmeticFunction.ColossallyAbundant.Pillars` (currently declares `robin_divisor_sum_inequality` as a `megatheorem` axiom), `PaperLib.NumberTheory.PrimeCounting.ModifiedMertens.RobinCriterion`, `PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserRobin`, `PaperLib.NumberTheory.LSeries.RiemannHypothesis`.
  - **Remaining work:** Discharge `RiemannHypothesis → Robin` (notably Nicolas 1983 / Robin 1984 reduction from von Koch/Schoenfeld on $\vartheta(x)$ + finite verification for $n \le 5040$), deduce Lagarias (2002) for all $n \ge 1$, audit axioms, and write dated Markdown + arXiv LaTeX + PDF.
  - **Resumes:** Run `./scripts/new_paper.sh 04-robin-lagarias-divisor-bounds RobinLagariasDivisorBounds` and build in `04-robin-lagarias-divisor-bounds/lean/`.

- ⭕ **2.5 `05-mertens-farey-li` — Mertens Function, Farey Sequences & Li's Criterion [RH ($\zeta$)]:**
  - **Target:** Formalize unconditional/RH-conditional Mertens bound $M(x) = O_\varepsilon(x^{1/2+\varepsilon})$, the Franel–Landau Farey sequence discrepancy equivalence, and Li's criterion ($\lambda_n > 0$ for all $n \ge 1$).
  - **Existing `PaperLib` foundation:** `PaperLib.NumberTheory.MoebiusAsymptotics.LittlewoodRH`, `PaperLib.NumberTheory.LSeries.MertensRH`, `PaperLib.NumberTheory.LSeries.MertensPrimeRH`, `PaperLib.NumberTheory.Farey.Discrepancy`, `PaperLib.NumberTheory.Farey.Sequence`, `PaperLib.NumberTheory.LSeries.RiemannHypothesis`. (No existing `PaperLib` module for Li's criterion.)
  - **Remaining work:** Connect Farey discrepancy and Littlewood's Mertens bound to `RiemannHypothesis`, formalize Keiper–Li coefficients $\lambda_n$ and positivity under RH, audit axioms, and write dated Markdown + arXiv LaTeX + PDF.
  - **Resumes:** Run `./scripts/new_paper.sh 05-mertens-farey-li MertensFareyLi` and build in `05-mertens-farey-li/lean/`.

- ⭕ **2.6 `06-abelian-erh` — Extended Riemann Hypothesis for Cyclotomic and Abelian Number Fields [Dirichlet GRH]:**
  - **Target:** Prove the converse direction missing in `PaperLib`: `GeneralizedRiemannHypothesis → ∀ K abelian / ℚ, NumberField.RiemannHypothesis K` (via Kronecker–Weber and Takagi–Artin factorization of Dedekind zeta functions into Dirichlet $L$-functions), plus the unconditional instantiation from `PaperLib`'s Dirichlet GRH pillar. Placed directly at the start of the Dirichlet-GRH series as the structural bridge between $\mathbb{Q}$ and abelian/quadratic fields (`2.7` and `2.11` interact with imaginary quadratic Dedekind/class-group objects, whereas `2.8`–`2.10` and `2.12` directly apply Dirichlet GRH over $\mathbb{Q}$).
  - **Existing `PaperLib` foundation:** `PaperLib.NumberTheory.ClassFieldHecke.CyclotomicRiemannHypothesis`, `PaperLib.NumberTheory.RiemannHypothesis.Dedekind`, `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis`.
  - **Remaining work:** Prove `GeneralizedRiemannHypothesis → NumberField.RiemannHypothesis (CyclotomicField q ℚ)` and extend via Kronecker–Weber (`IsAbelianGalois ℚ K`) to all finite abelian extensions $K/\mathbb{Q}$, audit axioms, and write dated Markdown + arXiv LaTeX + PDF.
  - **Resumes:** Run `./scripts/new_paper.sh 06-abelian-erh AbelianERH` and build in `06-abelian-erh/lean/`.

- ⭕ **2.7 `07-euler-idoneal-numbers` — Completeness of Euler's 65 Idoneal Numbers (Weinberger 1973) [Dirichlet GRH]:**
  - **Target:** Formalize Weinberger's (1973) theorem under Dirichlet GRH that Euler's 65 idoneal numbers ($1, \dots, 1848$) are complete, then instantiate unconditionally.
  - **Existing `PaperLib` foundation:** `PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber`, `PaperLib.NumberTheory.BinaryQuadraticForm.Ambiguous`, `PaperLib.NumberTheory.ClassGroup.ClassNumberBounds`, `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis`.
  - **Remaining work:** Formalize the idoneal-number genus/class-group exponent criterion, GRH-effective lower bound ruling out any exception beyond 1848, and verified finite exhaustion up to the threshold (major multi-week effort), plus dated Markdown + arXiv LaTeX + PDF.
  - **Resumes:** Run `./scripts/new_paper.sh 07-euler-idoneal-numbers EulerIdonealNumbers` and build in `07-euler-idoneal-numbers/lean/`.

- ⭕ **2.8 `08-deterministic-miller-rabin` — Deterministic Miller–Rabin Primality Test (Miller 1976 / Bach 1990) [Dirichlet GRH]:**
  - **Target:** Formalize an executable deterministic Miller–Rabin algorithm testing bases $2 \le a \le \min(n - 1, \lfloor 2(\ln n)^2 \rfloor)$ and prove soundness and completeness under Dirichlet GRH (and unconditionally via Alpöge GRH).
  - **Existing `PaperLib` foundation:** `PaperLib.NumberTheory.RiemannHypothesis.Generalized`, `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis`. (Upstream `formal-papers` PR #57 on basic Miller–Rabin soundness is still open and not in local `PaperLib`.)
  - **Remaining work:** Formalize strong pseudoprime witness subgroup structure, Bach's explicit $2(\ln n)^2$ non-witness character bound under Dirichlet GRH, certified executable `decide`/decision procedure, audit axioms, and write dated Markdown + arXiv LaTeX + PDF.
  - **Resumes:** Run `./scripts/new_paper.sh 08-deterministic-miller-rabin DeterministicMillerRabin` and build in `08-deterministic-miller-rabin/lean/`.

- ⭕ **2.9 `09-least-quadratic-nonresidue-tonelli-shanks` — Least Quadratic Non-Residue & Deterministic Tonelli–Shanks [Dirichlet GRH]:**
  - **Target:** Prove Ankeny/Bach's bound $n_p < 2(\ln p)^2$ for the least quadratic non-residue modulo an odd prime $p$ under Dirichlet GRH, and verify deterministic polynomial-time Tonelli–Shanks square-root extraction mod $p$.
  - **Existing `PaperLib` foundation:** `PaperLib.NumberTheory.RiemannHypothesis.Generalized`, `PaperLib.NumberTheory.Cyclotomic.QuadraticResidue`, `PaperLib.NumberTheory.CarmichaelNumber.QuadraticResiduePillar`, `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis`.
  - **Remaining work:** Prove Bach's quadratic-character sum bound under GRH, formalize Tonelli–Shanks termination and correctness using the bounded non-residue search, audit axioms, and write dated Markdown + arXiv LaTeX + PDF.
  - **Resumes:** Run `./scripts/new_paper.sh 09-least-quadratic-nonresidue-tonelli-shanks LeastQuadraticNonresidue` and build in `09-least-quadratic-nonresidue-tonelli-shanks/lean/`.

- ⭕ **2.10 `10-linnik-arithmetic-progressions` — Least Prime in Arithmetic Progressions (Linnik under GRH) [Dirichlet GRH]:**
  - **Target:** Formalize the conditional (and GRH-instantiated) upper bound $p(a, q) = O(\varphi(q)^2 (\log q)^2)$ for the least prime $p \equiv a \pmod q$ ($\gcd(a,q)=1$).
  - **Existing `PaperLib` foundation:** `PaperLib.NumberTheory.RiemannHypothesis.Generalized`, `PaperLib.NumberTheory.ClassFieldHecke.Linnik.SmoothKernel`, `PaperLib.NumberTheory.ClassFieldHecke.Linnik.ContourBounds`, `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis`.
  - **Remaining work:** Specialize explicit formula / smoothed character sum estimates under Dirichlet GRH to obtain the $\varphi(q)^2 (\log q)^2$ bound, audit axioms, and write dated Markdown + arXiv LaTeX + PDF.
  - **Resumes:** Run `./scripts/new_paper.sh 10-linnik-arithmetic-progressions LinnikArithmeticProgressions` and build in `10-linnik-arithmetic-progressions/lean/`.

- ⭕ **2.11 `11-littlewood-class-number-bounds` — Effective Sharp Class Number Lower Bounds (Littlewood 1928) [Dirichlet GRH]:**
  - **Target:** Formalize Littlewood's conditional lower bound $L(1, \chi_d) \gg 1 / \log\log |d|$ and the resulting effective class number lower bound $h(d) \gg \sqrt{|d|} / \log\log |d|$ for imaginary quadratic fields under Dirichlet GRH.
  - **Existing `PaperLib` foundation:** `PaperLib.NumberTheory.ClassGroup.ClassNumberBounds`, `PaperLib.NumberTheory.QuadraticOrder.ImaginaryClassNumber`, `PaperLib.NumberTheory.RiemannHypothesis.Generalized`, `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis`.
  - **Remaining work:** Prove Littlewood's $L(1, \chi_d)$ lower bound from Dirichlet GRH and connect it via Dirichlet's class number formula to $h(d)$, audit axioms, and write dated Markdown + arXiv LaTeX + PDF.
  - **Resumes:** Run `./scripts/new_paper.sh 11-littlewood-class-number-bounds LittlewoodClassNumberBounds` and build in `11-littlewood-class-number-bounds/lean/`.

- ⭕ **2.12 `12-goldbach-exceptional-set-linnik` — Goldbach Exceptional Set & Binary Goldbach–Linnik ($K = 7$) [Dirichlet GRH]:**
  - **Target:** Formalize the GRH-conditional binary Goldbach exceptional-set bound $E(X) = O(X^{1/2}(\log X)^c)$ and/or the Goldbach–Linnik representation with $K = 7$ powers of $2$ (Pintz–Ruzsa 2003 / Heath-Brown–Puchta 2002 under GRH), instantiated unconditionally.
  - **Existing `PaperLib` foundation:** `PaperLib.NumberTheory.Prime.Goldbach.Basic`, `PaperLib.NumberTheory.Prime.Goldbach.CircleMethodAsymptotic`, `PaperLib.NumberTheory.Prime.Goldbach.SingularSeries`, `PaperLib.NumberTheory.RiemannHypothesis.Generalized`, `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis`.
  - **Remaining work:** Develop circle-method major/minor-arc bounds under Dirichlet GRH, prove the exceptional-set and/or $K = 7$ theorem, audit axioms, and write dated Markdown + arXiv LaTeX + PDF.
  - **Resumes:** Run `./scripts/new_paper.sh 12-goldbach-exceptional-set-linnik GoldbachExceptionalSet` and build in `12-goldbach-exceptional-set-linnik/lean/`.
