module

public import VonKochPrimeError.Core
public import VonKochPrimeError.Unconditional

/-!
# Sharp Prime-Counting Error Bounds (von Koch / Schoenfeld) (`02-von-koch-prime-error`)

Root umbrella module re-exporting:

- `VonKochPrimeError.Core`: unconditional Abel summation transfers (`ψ`, `θ`, `π - Li`, `π - li`),
  sharp Schoenfeld `1 / (8π)` bounds with explicit `-(1 / 8) √x log x` secondary savings at
  `x ≥ exp 400`, sharp `1 / (8π)` bounds for `π(⌊x⌋₊) - Li(x)` and `π(⌊x⌋₊) - li(x)`, and six
  complete equivalent characterizations of `RiemannHypothesis`, all strictly under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`);
- `VonKochPrimeError.Unconditional`: unconditional instantiation via `PaperLib`'s canonical
  Riemann Hypothesis pillar `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`.
-/
