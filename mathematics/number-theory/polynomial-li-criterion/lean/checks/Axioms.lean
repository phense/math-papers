-- SPDX-License-Identifier: CC-BY-4.0
import PolynomialLiCriterion

-- Classification
#print axioms PolynomialLi.Universal
#print axioms PolynomialLi.FiniteTest
#print axioms PolynomialLi.finite_obstruction
#print axioms PolynomialLi.finiteTest_iff_modular
#print axioms PolynomialLi.universal_iff_modular
#print axioms PolynomialLi.sampling_iff_modular

-- Criteria
#print axioms PolynomialLi.sampling_criterion
#print axioms PolynomialLi.polynomial_li_criterion
#print axioms PolynomialLi.polynomial_pos_of_rh
#print axioms PolynomialLi.sampling_failure
#print axioms PolynomialLi.polynomial_failure
#print axioms PolynomialLi.polynomial_limits
#print axioms PolynomialLi.modular_criterion
#print axioms PolynomialLi.modular_failure
#print axioms PolynomialLi.sextic_example

-- Derivative
#print axioms PolynomialLi.iteratedDeriv_substitution
#print axioms PolynomialLi.liCoeff_eq_derivative_at_one

-- Dominant
#print axioms PolynomialLi.Dominant
#print axioms PolynomialLi.Dominant.nonempty
#print axioms PolynomialLi.Dominant.pos
#print axioms PolynomialLi.Dominant.unique
#print axioms PolynomialLi.Admissible.exists_dominant
#print axioms PolynomialLi.Dominant.gap
#print axioms PolynomialLi.signal
#print axioms PolynomialLi.Dominant.unit
#print axioms PolynomialLi.Dominant.abs_signal
#print axioms PolynomialLi.Dominant.sum_eq
#print axioms PolynomialLi.Dominant.remainder
#print axioms PolynomialLi.Dominant.normalized

-- Endpoint
#print axioms PolynomialLi.Dominant.endpoint
#print axioms PolynomialLi.endpoint_example

-- Frequency
#print axioms PolynomialLi.hits
#print axioms PolynomialLi.lowerDensity
#print axioms PolynomialLi.BoundedGaps.mono_eventually
#print axioms PolynomialLi.BoundedGaps.frequently
#print axioms PolynomialLi.BoundedGaps.blocks
#print axioms PolynomialLi.density_of_blocks
#print axioms PolynomialLi.BoundedGaps.positive
#print axioms PolynomialLi.simultaneous_returns
#print axioms PolynomialLi.square_recurrence

-- Intersective
#print axioms PolynomialLi.BoundedGaps.symm_density
#print axioms PolynomialLi.translated_returns
#print axioms PolynomialLi.intersective_returns
#print axioms PolynomialLi.sampling_modular

-- Modular
#print axioms PolynomialLi.modular_multiset_criterion
#print axioms PolynomialLi.modular_multiset_failure
#print axioms PolynomialLi.sextic
#print axioms PolynomialLi.sextic_sampling

-- Multiset
#print axioms PolynomialLi.ZeroSum
#print axioms PolynomialLi.Reflected
#print axioms PolynomialLi.points
#print axioms PolynomialLi.liSum
#print axioms PolynomialLi.admissible_points_iff
#print axioms PolynomialLi.reflected_disk_iff
#print axioms PolynomialLi.multiset_criterion
#print axioms PolynomialLi.multiset_failure

-- Obstruction
#print axioms PolynomialLi.StripFamily
#print axioms PolynomialLi.StripFamily.nonzero
#print axioms PolynomialLi.StripFamily.reflected
#print axioms PolynomialLi.Polygon.phase
#print axioms PolynomialLi.Polygon.norm_phase
#print axioms PolynomialLi.Polygon.phase_pow_ne
#print axioms PolynomialLi.Polygon.phase_nonreal
#print axioms PolynomialLi.Polygon.sum_powers
#print axioms PolynomialLi.Polygon.primary
#print axioms PolynomialLi.Polygon.transform_primary
#print axioms PolynomialLi.Polygon.primary_nonreal
#print axioms PolynomialLi.Polygon.radius

-- Polygon
#print axioms PolynomialLi.Polygon.orbit
#print axioms PolynomialLi.Polygon.Idx
#print axioms PolynomialLi.Polygon.family
#print axioms PolynomialLi.Polygon.strip_family
#print axioms PolynomialLi.Polygon.off_line
#print axioms PolynomialLi.Polygon.sum_inv_powers
#print axioms PolynomialLi.Polygon.sum_transforms
#print axioms PolynomialLi.Polygon.liSum_eq_card

-- Profile
#print axioms PolynomialLi.profile
#print axioms PolynomialLi.Dominant.profile_returns
#print axioms PolynomialLi.Dominant.profile_error
#print axioms PolynomialLi.Dominant.profile_gaps
#print axioms PolynomialLi.Dominant.cluster_iff

-- Rate
#print axioms PolynomialLi.negativeRoot
#print axioms PolynomialLi.scaled_root_limit
#print axioms PolynomialLi.Dominant.uniform_upper
#print axioms PolynomialLi.Dominant.amplitude
#print axioms PolynomialLi.Dominant.root_limsup
#print axioms PolynomialLi.Failure
#print axioms PolynomialLi.Dominant.failure

-- Recurrence
#print axioms PolynomialLi.BoundedGaps
#print axioms PolynomialLi.boundedGaps_of_idempotents
#print axioms PolynomialLi.difference_degree
#print axioms PolynomialLi.tendsto_zpow_eval_idempotent
#print axioms PolynomialLi.polynomial_returns

-- Sampling
#print axioms PolynomialLi.index
#print axioms PolynomialLi.index_pos_iff
#print axioms PolynomialLi.index_square
#print axioms PolynomialLi.index_tendsto
#print axioms PolynomialLi.Sampling
#print axioms PolynomialLi.sampling_polynomial
#print axioms PolynomialLi.sampling_square
#print axioms PolynomialLi.Test
#print axioms PolynomialLi.Bad
#print axioms PolynomialLi.Dominant.signal_returns
#print axioms PolynomialLi.Dominant.bad_gaps
#print axioms PolynomialLi.Dominant.bad_density
#print axioms PolynomialLi.Dominant.half_lt
#print axioms PolynomialLi.Dominant.not_test
#print axioms PolynomialLi.Admissible.test_iff

-- Square
#print axioms PolynomialLi.zetaPoints
#print axioms PolynomialLi.liCoeff_eq
#print axioms PolynomialLi.zeta_disk_iff
#print axioms PolynomialLi.zeta_dominant
#print axioms PolynomialLi.square_failure
#print axioms PolynomialLi.square_criterion

-- Tail
#print axioms PolynomialLi.term
#print axioms PolynomialLi.coeff
#print axioms PolynomialLi.Admissible
#print axioms PolynomialLi.weight
#print axioms PolynomialLi.Admissible.weight_sum
#print axioms PolynomialLi.weight_nonneg
#print axioms PolynomialLi.geom_bound
#print axioms PolynomialLi.term_bound
#print axioms PolynomialLi.Admissible.finite_above
#print axioms PolynomialLi.Admissible.summable
#print axioms PolynomialLi.admissible_iff_two_terms

-- Taylor
#print axioms MathPapers.MertensFareyLi.hasFPowerSeriesAt_liGeneratingFun
#print axioms MathPapers.MertensFareyLi.liCoeff_succ_eq_iteratedDeriv
#print axioms MathPapers.MertensFareyLi.liCoeff_succ_eq_iteratedDeriv_re

-- Transform
#print axioms MathPapers.MertensFareyLi.liZeroTransform
#print axioms MathPapers.MertensFareyLi.liComplexTerm
#print axioms MathPapers.MertensFareyLi.liZeroTransform_def
#print axioms MathPapers.MertensFareyLi.liZeroTransform_ne_zero
#print axioms MathPapers.MertensFareyLi.liZeroTransform_one_sub
#print axioms MathPapers.MertensFareyLi.liZeroTransform_conj
#print axioms MathPapers.MertensFareyLi.norm_sq_liZeroTransform
#print axioms MathPapers.MertensFareyLi.norm_liZeroTransform_eq_one_iff
#print axioms MathPapers.MertensFareyLi.one_lt_norm_liZeroTransform_iff

-- Unconditional
#print axioms PolynomialLi.Unconditional.polynomial_pos
#print axioms PolynomialLi.Unconditional.polynomial_test

-- Zeta
#print axioms MathPapers.MertensFareyLi.liRealTerm
#print axioms MathPapers.MertensFareyLi.liCoeff
#print axioms MathPapers.MertensFareyLi.liGeneratingFun
#print axioms MathPapers.MertensFareyLi.riemannHypothesis_iff_forall_zetaZeroVal_re_eq_half
#print axioms MathPapers.MertensFareyLi.zeta_admissible
#print axioms MathPapers.MertensFareyLi.summable_liRealTerm
#print axioms MathPapers.MertensFareyLi.liCoeff_zero
#print axioms MathPapers.MertensFareyLi.liRealTerm_nonneg_of_norm_eq_one
#print axioms MathPapers.MertensFareyLi.liCoeff_pos_of_rh
#print axioms MathPapers.MertensFareyLi.liCoeff_nonneg_of_rh
