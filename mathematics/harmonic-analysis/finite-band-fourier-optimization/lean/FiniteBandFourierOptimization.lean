-- SPDX-License-Identifier: CC-BY-4.0
module

public import FiniteBandFourierOptimization.Support
public import FiniteBandFourierOptimization.Geometric

/-!
# One-Sided Fourier Optimization at Finite Bandwidth

The namespace `MathPapers.FiniteBandFourierOptimization.Cutoff` contains
`exists_solution`, `common_support`, `support_bounds`, `linear_size`,
`concentration` and `shared_data`. They concern all Borel probability
measures on the nonnegative half-line with the specified positive mean.

The theorems `finite_reconstruction`, `reconstruct_minimum` and `tail_bounds`
hold for any selection of optimizers at any fixed positive mean.
`terminal_reconstruction` collects the assertions at mean one.
The uniform and shifted geometric grids have explicit error estimates for
exact and approximate inputs. See `GridData.balanced`, `GeometricData.error`,
`approximate_grid` and `approximate_geometric`.
-/
