module

public import RobinLagariasDivisorBounds.ExplicitPsi1Mertens
public import RobinLagariasDivisorBounds.CAStructure
public import RobinLagariasDivisorBounds.Certificates
public import RobinLagariasDivisorBounds.RobinTheorem
public import RobinLagariasDivisorBounds.LagariasTheorem

/-!
# Robin & Lagarias Sum-of-Divisors Inequalities (Core)

This module collects and re-exports the complete standard-axiom formalization across:
- `RobinLagariasDivisorBounds.ExplicitPsi1Mertens`: explicit RH-conditional `ψ₁`, `ψ`, `nextPrime`,
  `mertensPsiTailUB`, concavity, and `abelS2LB` bounds starting from
  `PaperLib.LSeries.chebyshev_psi1_explicit_formula`.
- `RobinLagariasDivisorBounds.CAStructure`: colossally abundant factorization structure,
  the CA `ψ`-miracle identity, and the unified margin theorem `ca_robinQuotient_lt_exp_gamma_of_margin`.
- `RobinLagariasDivisorBounds.Certificates`: pure-`Nat` kernel certificates (`decide +kernel`) for
  Regime 0 (`q = 13`), Regime 1 (`17 ≤ q ≤ 100,000`), Regime 2 (`100,000 ≤ q ≤ 200,000,000`),
  and small-`n` Lagarias (`2 ≤ n ≤ 5040`).
- `RobinLagariasDivisorBounds.RobinTheorem`: zero-calculus Regime 3 (`q ≥ 200,000,000`), Robin's
  inequality under RH (`n > 5040`), Ramanujan positivity, and bidirectional RH equivalences.
- `RobinLagariasDivisorBounds.LagariasTheorem`: Lagarias's inequality (`n ≥ 1`), DeTemple
  comparison, Nicolas `lcmUpto` oscillation converse, and the direct Robin–Lagarias equivalence.

Every declaration exported by `RobinLagariasDivisorBounds.Core` depends strictly on Lean's standard
axioms `[propext, Classical.choice, Quot.sound]`.
-/
