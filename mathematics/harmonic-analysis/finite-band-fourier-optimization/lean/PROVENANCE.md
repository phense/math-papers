# Analytic sources and changes

Peter Hense, 2026. Licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The file headers identify reused proofs. All project sources use the
`MathPapers.FiniteBandFourierOptimization` namespace. There is no Lake
dependency on a sibling checkout.

- **OneSidedSmoothing.** The source is Peter Hense's
  [public Lean library](https://github.com/phense/published-papers/tree/b43ef667eb05feecb8fd7d2699c46c178a1e22bd/02a-optimal-one-sided-smoothing/lean/OneSidedSmoothing)
  for [Optimal one-sided smoothing in the prime number theorem](https://doi.org/10.5281/zenodo.25232919).
  The full-band objective, the auxiliary density and its polar inequality
  are in [Foundation](FiniteBandFourierOptimization/Foundation).
  [Minimum](FiniteBandFourierOptimization/Foundation/Minimum.lean) proves
  attainment and finiteness directly from optimality. It needs neither a
  uniqueness theorem nor a series evaluation. Only the required estimates
  on the profile, its Fourier transform and changes of variables are retained.
- **SmoothingResearch.** Peter Hense developed the earlier finite-cutoff
  arguments as a supplement to his work on one-sided smoothing.
  The package contains the analytic proofs it uses. [Objective](FiniteBandFourierOptimization/Objective.lean)
  and [Attainment](FiniteBandFourierOptimization/Attainment.lean) separate
  the compact budget from the full-band problem. The zero point mass
  witnesses nonemptiness. [Duality](FiniteBandFourierOptimization/Duality)
  derives the supporting inequality for translated signed densities and the
  contractive compact test. [Contacts](FiniteBandFourierOptimization/Contacts)
  proves the contact conditions, radius, common grid and endpoint identities.
  The trial mean in the price proof now depends on the bandwidth. The
  [constant-phase comparison](../paper/finite-band-fourier-optimization.md#51-distance-to-a-constant-phase) replaces the
  second compact trial and the lower bound on the full transform.
  The count uses both stationary contacts and interlacing derivative zeros.
  All references to the series constant have been replaced by the real
  value of the extended-real infimum.
- **Concentration and support.** [Concentration](FiniteBandFourierOptimization/Concentration)
  uses a triangular average, a convolution square and a half-turn at the
  band edge. The rotation inequality comes from the earlier work.
  [Support](FiniteBandFourierOptimization/Support.lean) transfers the
  resulting quantitative sublevel estimates to all means, recovers the
  finite-set formulation and proves the bounds for topological supports.
- **Terminal integrals.** [Terminal](FiniteBandFourierOptimization/Terminal)
  adapts the envelope and crossing proofs from SmoothingResearch and
  two elementary continuity estimates from OneSidedSmoothing. The integral
  identity now covers every upper endpoint and every positive mean.
  [Reconstruction](FiniteBandFourierOptimization/Reconstruction.lean)
  includes the logarithmic tail bound, absolute convergence and the
  identification with the extended-real infimum.
- **Finite data.** [Sampling](FiniteBandFourierOptimization/Sampling.lean)
  turns the left sum of supporting slopes into the right sum on any
  grid with a fixed ratio of step sizes. [Geometric](FiniteBandFourierOptimization/Geometric.lean)
  specializes the bound to a growing interval with last node n.
  [Endpoint stability](FiniteBandFourierOptimization/EndpointStability.lean)
  compares the supporting line with a quadratic upper bound for a single
  trial. This gives a certificate for sample laws with known cost gaps.

The package pins [FormalPapers](https://github.com/google-deepmind/formal-papers/tree/5db6070952aefa02768874818dcfe51087ffacb2).
[The manifest](lake-manifest.json) records the transitive dependencies,
including Mathlib and TauCeti. The imports from those libraries retain
their upstream licenses.
