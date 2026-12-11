module

public import CramerPrimeGaps.HannDiff
public import CramerPrimeGaps.ShortIntervals
public import CramerPrimeGaps.MeanSquare

/-!
# Cramér Prime Gap Bounds, Short-Interval Primes, and Mean-Square Estimates (Core)

This module collects and re-exports the conditional Riemann Hypothesis development across
`CramerPrimeGaps.HannDiff`, `CramerPrimeGaps.ShortIntervals`, and `CramerPrimeGaps.MeanSquare`.

Every declaration exported by this module depends strictly on Lean's standard axioms
`[propext, Classical.choice, Quot.sound]`, taking `RiemannHypothesis` explicitly as a
hypothesis wherever the Riemann Hypothesis is invoked, and proving every Cramér,
Schoenfeld, cube-interval, short-interval asymptotic, and Selberg mean-square bound from
scratch.
-/
