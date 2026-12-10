module

public import LindelofHypothesis.Core
public import LindelofHypothesis.Unconditional

/-!
# The Lindelöf Hypothesis (`01-lindelof-hypothesis`)

Root umbrella module re-exporting:

- `LindelofHypothesis.Core`: unconditional lower bounds on `χ(s)` and
  `Lindelof.lindelofMu riemannZeta`, the three-way equivalence with `LindelofHypothesis`, and the
  conditional RH consequence suite under standard Lean axioms only;
- `LindelofHypothesis.Unconditional`: unconditional instantiation via `PaperLib`'s canonical
  Riemann Hypothesis pillar `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`.
-/
