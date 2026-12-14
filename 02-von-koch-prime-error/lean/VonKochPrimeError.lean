module

public import VonKochPrimeError.Core
public import VonKochPrimeError.Margins
public import VonKochPrimeError.GenericTests
public import VonKochPrimeError.TiltedPair
public import VonKochPrimeError.FromPrimes
public import VonKochPrimeError.Unconditional

/-!
# The prime number theorem via averaged prime sums

Import `VonKochPrimeError.Core` for the adaptive Hann estimate, signed transfer,
and von Koch criteria with no external RH axiom.
`Margins` gives the fixed-power equivalences before any arithmetic comparison.
`TiltedPair` prescribes the line of zeros for a two-point multiplier.
`ScaledTests` handles arbitrary prescribed weights by finite rescaling.
`GenericTests` proves that one rescaling suffices outside a countable set.
`PrimeTests` derives RH from a fixed pair of dilations and the comparison proofs.
`Unconditional` applies that proof to the explicit and asymptotic prime errors.
`FromPrimes` applies RH to the prime sums, the distribution bound and moments.
`Endpoint` removes the regular band and upper cutoff from the prime test.
`SingleCriterion` characterizes the von Koch bound by a single window on
arbitrary fixed powers of integers, with a purely integer formulation.
`Readout` recovers the three pointwise errors to within 3√x from one fixed
window. `Observation` and `ObservationOscillation` relate its three-point
differences to possible improvements and to Littlewood's lower bound.
`SquareRecovery` reconstructs all three errors from perturbed square samples.
`SquareCriteria` and `ReadOscillation` prove the rates, one-sided converses
and oscillations directly, independently of the arithmetic comparison.
`GapExpansion` separates the prime squares, the zero sum and the cubic term.
`GapThreshold` and `GapRange` give the exact tolerance for the sign alone.
`SampleSpectrum` bounds the error of finite frequency measurements.
`MeasuredOrder` recovers the analytic order at each fixed point of the line.
-/
