import VonKochPrimeError

open MathPapers.VonKochPrimeError

-- Adaptive
#check splitLog
#print axioms splitLog
#check band
#print axioms band
#check envelope
#print axioms envelope
#check adaptive_bound
#print axioms adaptive_bound
#check envelope_saving
#print axioms envelope_saving
#check common_saving
#print axioms common_saving
#check strong_saving
#print axioms strong_saving
#check arbitrary_saving
#print axioms arbitrary_saving

-- Core
#check abs_psi_sub_self_lt_schoenfeld_with_saving_of_rh
#print axioms abs_psi_sub_self_lt_schoenfeld_with_saving_of_rh
#check abs_theta_sub_self_lt_schoenfeld_with_saving_of_rh
#print axioms abs_theta_sub_self_lt_schoenfeld_with_saving_of_rh
#check abs_psi_sub_self_lt_sqrt_mul_log_sq_div_eight_pi_of_rh
#print axioms abs_psi_sub_self_lt_sqrt_mul_log_sq_div_eight_pi_of_rh
#check abs_theta_sub_self_lt_sqrt_mul_log_sq_div_eight_pi_of_rh
#print axioms abs_theta_sub_self_lt_sqrt_mul_log_sq_div_eight_pi_of_rh
#check prime_saving
#print axioms prime_saving
#check exists_abs_primeCounting_sub_logIntegral_lt_sqrt_mul_log_div_eight_pi_of_rh
#print axioms exists_abs_primeCounting_sub_logIntegral_lt_sqrt_mul_log_div_eight_pi_of_rh
#check exists_abs_primeCounting_sub_pvLogIntegral_lt_sqrt_mul_log_div_eight_pi_of_rh
#print axioms exists_abs_primeCounting_sub_pvLogIntegral_lt_sqrt_mul_log_div_eight_pi_of_rh
#check isBigO_psi_sub_self_of_rh
#print axioms isBigO_psi_sub_self_of_rh
#check isBigO_theta_sub_self_of_rh
#print axioms isBigO_theta_sub_self_of_rh
#check isBigO_primeCounting_sub_logIntegral_of_rh
#print axioms isBigO_primeCounting_sub_logIntegral_of_rh
#check isBigO_primeCounting_sub_pvLogIntegral_of_rh
#print axioms isBigO_primeCounting_sub_pvLogIntegral_of_rh
#check riemannHypothesis_iff_forall_abs_psi_sub_lt_rpow
#print axioms riemannHypothesis_iff_forall_abs_psi_sub_lt_rpow
#check riemannHypothesis_iff_exists_abs_psi_sub_lt_sqrt_mul_log_sq_div_eight_pi
#print axioms riemannHypothesis_iff_exists_abs_psi_sub_lt_sqrt_mul_log_sq_div_eight_pi
#check riemannHypothesis_iff_forall_abs_primeCounting_sub_logIntegral_le_rpow
#print axioms riemannHypothesis_iff_forall_abs_primeCounting_sub_logIntegral_le_rpow
#check riemannHypothesis_iff_exists_abs_primeCounting_sub_logIntegral_lt_sqrt_mul_log_div_eight_pi
#print axioms riemannHypothesis_iff_exists_abs_primeCounting_sub_logIntegral_lt_sqrt_mul_log_div_eight_pi
#check riemannHypothesis_iff_forall_abs_primeCounting_sub_pvLogIntegral_le_rpow
#print axioms riemannHypothesis_iff_forall_abs_primeCounting_sub_pvLogIntegral_le_rpow
#check riemannHypothesis_iff_exists_abs_primeCounting_sub_pvLogIntegral_lt_sqrt_mul_log_div_eight_pi
#print axioms riemannHypothesis_iff_exists_abs_primeCounting_sub_pvLogIntegral_lt_sqrt_mul_log_div_eight_pi

-- Foundation
#check logIntegral_mono
#print axioms logIntegral_mono
#check logIntegral_mul_log_sub_integral_eq
#print axioms logIntegral_mul_log_sub_integral_eq
#check theta_sub_self_eq_primeCounting_sub_logIntegral
#print axioms theta_sub_self_eq_primeCounting_sub_logIntegral
#check intervalIntegrable_theta_sub_div_mul_log_sq
#print axioms intervalIntegrable_theta_sub_div_mul_log_sq
#check primeCounting_sub_logIntegral_eq_theta_sub_self
#print axioms primeCounting_sub_logIntegral_eq_theta_sub_self
#check exists_abs_theta_sub_lt_rpow_of_psi
#print axioms exists_abs_theta_sub_lt_rpow_of_psi
#check exists_abs_theta_sub_lt_rpow_of_primeCounting_sub_logIntegral
#print axioms exists_abs_theta_sub_lt_rpow_of_primeCounting_sub_logIntegral
#check le_hann_chebyshevPsi_mul_exp
#print axioms le_hann_chebyshevPsi_mul_exp
#check zetaZeroSum_le_of_rh
#print axioms zetaZeroSum_le_of_rh
#check hannLeftLineBound_le_log_poly
#print axioms hannLeftLineBound_le_log_poly

-- Signed
#check defect
#print axioms defect
#check defect_eq
#print axioms defect_eq
#check right_defect
#print axioms right_defect
#check log_margin
#print axioms log_margin
#check signed_transfer
#print axioms signed_transfer
#check abs_pv_two
#print axioms abs_pv_two

-- Prime tests
#check PassesAt
#print axioms PassesAt
#check mask_eq_zero_at
#print axioms mask_eq_zero_at
#check rh_of_cover
#print axioms rh_of_cover
#check mask_eq_zero
#print axioms mask_eq_zero
#check rh_of_separating_tests
#print axioms rh_of_separating_tests
#check pairAverage
#print axioms pairAverage
#check pair_visible
#print axioms pair_visible
#check rh_of_pair_test
#print axioms rh_of_pair_test
#check rh_from_prime_sums
#print axioms rh_from_prime_sums

-- Unconditional
#check Unconditional.signed_transfer
#print axioms Unconditional.signed_transfer
#check Unconditional.adaptive_bound
#print axioms Unconditional.adaptive_bound
#check Unconditional.common_saving
#print axioms Unconditional.common_saving
#check Unconditional.strong_saving
#print axioms Unconditional.strong_saving
#check Unconditional.arbitrary_saving
#print axioms Unconditional.arbitrary_saving
#check Unconditional.prime_saving
#print axioms Unconditional.prime_saving
#check Unconditional.abs_psi_sub_self_lt_schoenfeld_with_saving
#print axioms Unconditional.abs_psi_sub_self_lt_schoenfeld_with_saving
#check Unconditional.abs_theta_sub_self_lt_schoenfeld_with_saving
#print axioms Unconditional.abs_theta_sub_self_lt_schoenfeld_with_saving
#check Unconditional.abs_psi_sub_self_lt_sqrt_mul_log_sq_div_eight_pi
#print axioms Unconditional.abs_psi_sub_self_lt_sqrt_mul_log_sq_div_eight_pi
#check Unconditional.abs_theta_sub_self_lt_sqrt_mul_log_sq_div_eight_pi
#print axioms Unconditional.abs_theta_sub_self_lt_sqrt_mul_log_sq_div_eight_pi
#check Unconditional.exists_abs_primeCounting_sub_logIntegral_lt_sqrt_mul_log_div_eight_pi
#print axioms Unconditional.exists_abs_primeCounting_sub_logIntegral_lt_sqrt_mul_log_div_eight_pi
#check Unconditional.exists_abs_primeCounting_sub_pvLogIntegral_lt_sqrt_mul_log_div_eight_pi
#print axioms Unconditional.exists_abs_primeCounting_sub_pvLogIntegral_lt_sqrt_mul_log_div_eight_pi
#check Unconditional.exists_abs_psi_sub_self_lt_rpow
#print axioms Unconditional.exists_abs_psi_sub_self_lt_rpow
#check Unconditional.exists_abs_theta_sub_self_lt_rpow
#print axioms Unconditional.exists_abs_theta_sub_self_lt_rpow
#check Unconditional.exists_abs_primeCounting_sub_logIntegral_le_rpow
#print axioms Unconditional.exists_abs_primeCounting_sub_logIntegral_le_rpow
#check Unconditional.exists_abs_primeCounting_sub_pvLogIntegral_le_rpow
#print axioms Unconditional.exists_abs_primeCounting_sub_pvLogIntegral_le_rpow
#check Unconditional.isBigO_psi_sub_self
#print axioms Unconditional.isBigO_psi_sub_self
#check Unconditional.isBigO_theta_sub_self
#print axioms Unconditional.isBigO_theta_sub_self
#check Unconditional.isBigO_primeCounting_sub_logIntegral
#print axioms Unconditional.isBigO_primeCounting_sub_logIntegral
#check Unconditional.isBigO_primeCounting_sub_pvLogIntegral
#print axioms Unconditional.isBigO_primeCounting_sub_pvLogIntegral

-- Rate
#check edge
#print axioms edge
#check edge_pos
#print axioms edge_pos
#check log_scale
#print axioms log_scale
#check ExcessAt
#print axioms ExcessAt
#check PassesRate
#print axioms PassesRate
#check EventuallyPassesRate
#print axioms EventuallyPassesRate
#check comparisonExponent
#print axioms comparisonExponent
#check comparison_margin
#print axioms comparison_margin
#check comparison_excess
#print axioms comparison_excess
#check comparison_exponent_range
#print axioms comparison_exponent_range

-- Detection
#check excess_at_rate
#print axioms excess_at_rate
#check mask_eq_zero_of_rate
#print axioms mask_eq_zero_of_rate
#check quasi_of_rate
#print axioms quasi_of_rate

-- Transport
#check window_mass
#print axioms window_mass
#check primeSample_le_of_theta
#print axioms primeSample_le_of_theta
#check regular_dilation
#print axioms regular_dilation

-- Recovery
#check ThetaBound
#print axioms ThetaBound
#check PrimeError
#print axioms PrimeError
#check ThetaBound.primeError
#print axioms ThetaBound.primeError
#check uniform_recovery
#print axioms uniform_recovery
#check eventual_of_primeError
#print axioms eventual_of_primeError

-- Criterion
#check VisibleAbove
#print axioms VisibleAbove
#check pair_visible_above
#print axioms pair_visible_above
#check EventuallyPassesRate.frequently
#print axioms EventuallyPassesRate.frequently
#check eventual_of_quasi
#print axioms eventual_of_quasi
#check rate_iff_quasi
#print axioms rate_iff_quasi
#check rate_iff_eventual
#print axioms rate_iff_eventual
#check rate_iff_theta
#print axioms rate_iff_theta
#check rate_iff_primeError
#print axioms rate_iff_primeError
#check pair_rate_iff_rh
#print axioms pair_rate_iff_rh
#check passesAt_iff_rate
#print axioms passesAt_iff_rate
#check passesAt_iff_quasi
#print axioms passesAt_iff_quasi
#check comparison_exponent_eq
#print axioms comparison_exponent_eq
#check comparison_exponent_limit
#print axioms comparison_exponent_limit

-- ErrorTests
#check PsiBound
#print axioms PsiBound
#check CountBound
#print axioms CountBound
#check PsiBound.theta
#print axioms PsiBound.theta
#check CountBound.theta
#print axioms CountBound.theta
#check rate_iff_psi
#print axioms rate_iff_psi
#check rate_iff_count
#print axioms rate_iff_count
#check pair_test_iff_count
#print axioms pair_test_iff_count
#check binary_test_iff_von_koch
#print axioms binary_test_iff_von_koch

-- Margins
#check Succeeds
#print axioms Succeeds
#check UpperOrder
#print axioms UpperOrder
#check LowerOrder
#print axioms LowerOrder
#check sparse_iff_of_upperOrder
#print axioms sparse_iff_of_upperOrder
#check eventual_iff_of_lowerOrder
#print axioms eventual_iff_of_lowerOrder
#check logMargin
#print axioms logMargin
#check logMargin_order
#print axioms logMargin_order
#check logarithmic_test_iff_count
#print axioms logarithmic_test_iff_count
#check eventual_logarithmic_test_iff_count
#print axioms eventual_logarithmic_test_iff_count

-- PrimeTests
#check uniform_prime_sums
#print axioms uniform_prime_sums
#check all_averages_pass
#print axioms all_averages_pass

-- Spectrum
#check Spectrum.normalized
#print axioms Spectrum.normalized
#check Spectrum.phase
#print axioms Spectrum.phase
#check Spectrum.coeff
#print axioms Spectrum.coeff
#check Spectrum.wave
#print axioms Spectrum.wave
#check Spectrum.partialSum
#print axioms Spectrum.partialSum
#check Spectrum.shell
#print axioms Spectrum.shell
#check Spectrum.mem_shell
#print axioms Spectrum.mem_shell
#check Spectrum.box_mono
#print axioms Spectrum.box_mono
#check Spectrum.partialSum_split
#print axioms Spectrum.partialSum_split
#check Spectrum.norm_phase
#print axioms Spectrum.norm_phase
#check Spectrum.norm_coeff
#print axioms Spectrum.norm_coeff
#check Spectrum.wave_continuous
#print axioms Spectrum.wave_continuous
#check Spectrum.norm_wave_le
#print axioms Spectrum.norm_wave_le
#check Spectrum.re_eq_half
#print axioms Spectrum.re_eq_half
#check Spectrum.zero_mode
#print axioms Spectrum.zero_mode
#check Spectrum.approximation
#print axioms Spectrum.approximation
#check Spectrum.local_approximation
#print axioms Spectrum.local_approximation

-- LowZeros
#check Spectrum.shell_conj
#print axioms Spectrum.shell_conj
#check Spectrum.mass_shell_le
#print axioms Spectrum.mass_shell_le
#check Spectrum.mass
#print axioms Spectrum.mass
#check Spectrum.norm_partialSum_le
#print axioms Spectrum.norm_partialSum_le
#check Spectrum.mass_difference
#print axioms Spectrum.mass_difference
#check Spectrum.mass_reserve
#print axioms Spectrum.mass_reserve
#check Spectrum.norm_partialSum_le_mass
#print axioms Spectrum.norm_partialSum_le_mass

-- LocalMean
#check Spectrum.local_mean
#print axioms Spectrum.local_mean

-- ZeroTail
#check Spectrum.kernel_bound
#print axioms Spectrum.kernel_bound
#check Spectrum.energy
#print axioms Spectrum.energy
#check Spectrum.dyadic_energy
#print axioms Spectrum.dyadic_energy
#check Spectrum.tail_energy
#print axioms Spectrum.tail_energy

-- LargeValues
#check Spectrum.jointError
#print axioms Spectrum.jointError
#check Spectrum.component_bounds
#print axioms Spectrum.component_bounds
#check Spectrum.joint_le
#print axioms Spectrum.joint_le
#check Spectrum.high_frequency_witness
#print axioms Spectrum.high_frequency_witness
#check Spectrum.large_values_height
#print axioms Spectrum.large_values_height
#check Spectrum.large_values
#print axioms Spectrum.large_values

-- Moments
#check Spectrum.factorial_moment
#print axioms Spectrum.factorial_moment
#check Spectrum.joint_nonneg
#print axioms Spectrum.joint_nonneg
#check Spectrum.joint_measurable
#print axioms Spectrum.joint_measurable
#check Spectrum.rootError
#print axioms Spectrum.rootError
#check Spectrum.root_moments
#print axioms Spectrum.root_moments
#check Spectrum.joint_moments
#print axioms Spectrum.joint_moments

-- FromPrimes
#check FromPrimes.large_values
#print axioms FromPrimes.large_values
#check FromPrimes.joint_moments
#print axioms FromPrimes.joint_moments

-- AbelWindow
#check Spectrum.abel_identity
#print axioms Spectrum.abel_identity
#check Spectrum.logWeight
#print axioms Spectrum.logWeight
#check Spectrum.logWeight_deriv
#print axioms Spectrum.logWeight_deriv
#check Spectrum.logWeight_integral
#print axioms Spectrum.logWeight_integral
#check Spectrum.primeDensityError
#print axioms Spectrum.primeDensityError
#check Spectrum.window_discrepancy
#print axioms Spectrum.window_discrepancy

-- Density
#check Spectrum.density_integrable
#print axioms Spectrum.density_integrable
#check Spectrum.density_block
#print axioms Spectrum.density_block
#check Spectrum.density_tail
#print axioms Spectrum.density_tail
#check Spectrum.signed_window
#print axioms Spectrum.signed_window

-- FromPrimes
#check FromPrimes.uniform_samples
#print axioms FromPrimes.uniform_samples
#check FromPrimes.unbounded_samples
#print axioms FromPrimes.unbounded_samples
#check FromPrimes.signed_window
#print axioms FromPrimes.signed_window

-- Endpoint
#check UniformSamples
#print axioms UniformSamples
#check uniform_of_rh
#print axioms uniform_of_rh
#check tailTerm
#print axioms tailTerm
#check TailEstimate
#print axioms TailEstimate
#check tails_of_uniform
#print axioms tails_of_uniform
#check sample_of_tail
#print axioms sample_of_tail
#check eventual_of_tail
#print axioms eventual_of_tail
#check tail_iff_rh
#print axioms tail_iff_rh
#check uniform_iff_rh
#print axioms uniform_iff_rh
#check tail_iff_von_koch
#print axioms tail_iff_von_koch

-- Signed
#check primitive_centered
#print axioms primitive_centered
#check primitive_control
#print axioms primitive_control
#check square_bias
#print axioms square_bias

-- SingleWindow
#check Single.ramp
#print axioms Single.ramp
#check Single.rate
#print axioms Single.rate
#check Single.window
#print axioms Single.window
#check Single.ramp_zero
#print axioms Single.ramp_zero
#check Single.rate_zero
#print axioms Single.rate_zero
#check Single.ramp_nonneg
#print axioms Single.ramp_nonneg
#check Single.ramp_le_one
#print axioms Single.ramp_le_one
#check Single.rate_bounds
#print axioms Single.rate_bounds
#check Single.ramp_deriv
#print axioms Single.ramp_deriv
#check Single.ramp_monotone
#print axioms Single.ramp_monotone
#check Single.ramp_lip
#print axioms Single.ramp_lip
#check Single.admissible
#print axioms Single.admissible
#check Single.weight
#print axioms Single.weight
#check Single.accumulate
#print axioms Single.accumulate
#check Single.sample
#print axioms Single.sample
#check Single.accumulate_summable
#print axioms Single.accumulate_summable
#check Single.accumulate_eq
#print axioms Single.accumulate_eq
#check Single.accumulate_deriv
#print axioms Single.accumulate_deriv
#check Single.sample_continuous
#print axioms Single.sample_continuous
#check Single.sample_eq
#print axioms Single.sample_eq
#check Single.finite_sample
#print axioms Single.finite_sample
#check Single.hard_sample
#print axioms Single.hard_sample

-- SinglePoles
#check Single.regular
#print axioms Single.regular
#check Single.regular_real
#print axioms Single.regular_real
#check Single.regular_meromorphic
#print axioms Single.regular_meromorphic
#check Single.deficitTransform
#print axioms Single.deficitTransform
#check Single.deficit_eq
#print axioms Single.deficit_eq
#check Single.hidden_zero
#print axioms Single.hidden_zero

-- Multiplier
#check Single.multiplier
#print axioms Single.multiplier
#check Single.multiplier_eq
#print axioms Single.multiplier_eq
#check Single.multiplier_zero
#print axioms Single.multiplier_zero
#check Single.multiplier_analytic
#print axioms Single.multiplier_analytic
#check Single.multiplier_visible
#print axioms Single.multiplier_visible
#check Single.laplace
#print axioms Single.laplace
#check Single.laplace_integrable
#print axioms Single.laplace_integrable
#check Single.laplace_translate
#print axioms Single.laplace_translate
#check Single.exp_integral
#print axioms Single.exp_integral
#check Single.laplace_ramp
#print axioms Single.laplace_ramp
#check Single.response
#print axioms Single.response
#check Single.response_bounds
#print axioms Single.response_bounds
#check Single.response_zero
#print axioms Single.response_zero
#check Single.response_continuous
#print axioms Single.response_continuous
#check Single.laplace_response
#print axioms Single.laplace_response

-- SingleTransform
#check Single.sample_nonneg
#print axioms Single.sample_nonneg
#check Single.laplace_sample
#print axioms Single.laplace_sample
#check Single.deficit
#print axioms Single.deficit
#check Single.Upper
#print axioms Single.Upper
#check Single.deficit_continuous
#print axioms Single.deficit_continuous
#check Single.deficit_integrable
#print axioms Single.deficit_integrable
#check Single.laplace_deficit
#print axioms Single.laplace_deficit
#check Single.extend_upper
#print axioms Single.extend_upper
#check Single.zero_free
#print axioms Single.zero_free
#check Single.rh_of_upper
#print axioms Single.rh_of_upper
#check Single.rh_of_sign
#print axioms Single.rh_of_sign

-- IntegratedTheta
#check Single.square_integral
#print axioms Single.square_integral
#check Single.theta_saving
#print axioms Single.theta_saving
#check Single.theta_two
#print axioms Single.theta_two
#check Single.theta_integral_eq
#print axioms Single.theta_integral_eq
#check Single.theta_negative
#print axioms Single.theta_negative
#check Single.theta_gap
#print axioms Single.theta_gap

-- SingleRiesz
#check Single.riesz
#print axioms Single.riesz
#check Single.rate_eq
#print axioms Single.rate_eq
#check Single.theta_primitive
#print axioms Single.theta_primitive
#check Single.riesz_loss
#print axioms Single.riesz_loss
#check Single.loss_small
#print axioms Single.loss_small
#check Single.integrated_bias
#print axioms Single.integrated_bias
#check Single.riesz_gap
#print axioms Single.riesz_gap
#check Single.rate_gap
#print axioms Single.rate_gap
#check Single.riesz_zero
#print axioms Single.riesz_zero
#check Single.riesz_saving
#print axioms Single.riesz_saving
#check Single.rate_saving
#print axioms Single.rate_saving
#check Single.rate_strict
#print axioms Single.rate_strict

-- SingleSign
#check Single.gap
#print axioms Single.gap
#check Single.residual
#print axioms Single.residual
#check Single.residual_sub
#print axioms Single.residual_sub
#check Single.residual_deriv
#print axioms Single.residual_deriv
#check Single.residual_strict
#print axioms Single.residual_strict
#check Single.strict
#print axioms Single.strict
#check Single.sign_iff_rh
#print axioms Single.sign_iff_rh
#check Single.strict_iff_rh
#print axioms Single.strict_iff_rh
#check Single.saving
#print axioms Single.saving
#check Single.scaled_gap
#print axioms Single.scaled_gap
#check Single.rh_of_riesz
#print axioms Single.rh_of_riesz
#check Single.rh_of_theta_integral
#print axioms Single.rh_of_theta_integral
#check Single.johnston_iff_rh
#print axioms Single.johnston_iff_rh

-- SingleStrip
#check Single.strip_primitive
#print axioms Single.strip_primitive
#check Single.strip_riesz
#print axioms Single.strip_riesz
#check Single.strip_rate
#print axioms Single.strip_rate
#check Single.strip_control
#print axioms Single.strip_control
#check Single.strip_sample
#print axioms Single.strip_sample

-- SingleMesh
#check Single.Mesh
#print axioms Single.Mesh
#check Single.SignMesh
#print axioms Single.SignMesh
#check Single.SignMesh.mesh
#print axioms Single.SignMesh.mesh
#check Single.mesh_of_quasi
#print axioms Single.mesh_of_quasi
#check Single.local_change
#print axioms Single.local_change
#check Single.mesh_step
#print axioms Single.mesh_step
#check Single.mesh_iterate
#print axioms Single.mesh_iterate
#check Single.mesh_iff_quasi
#print axioms Single.mesh_iff_quasi
#check Single.sign_mesh_iff_rh
#print axioms Single.sign_mesh_iff_rh

-- SinglePowers
#check Single.round_power
#print axioms Single.round_power
#check Single.power_tendsto
#print axioms Single.power_tendsto
#check Single.power_sign_iff_rh
#print axioms Single.power_sign_iff_rh
#check Single.power_iff_quasi
#print axioms Single.power_iff_quasi

-- SingleFinite
#check Single.primeSum
#print axioms Single.primeSum
#check Single.sample_log
#print axioms Single.sample_log
#check Single.primeSum_lt
#print axioms Single.primeSum_lt
#check Single.primeSum_saving
#print axioms Single.primeSum_saving
#check Single.primeSum_iff_rh
#print axioms Single.primeSum_iff_rh
#check Single.primeSum_power_iff_quasi
#print axioms Single.primeSum_power_iff_quasi
#check Single.exponent
#print axioms Single.exponent
#check Single.primeProduct
#print axioms Single.primeProduct
#check Single.comparison
#print axioms Single.comparison
#check Single.product_pos
#print axioms Single.product_pos
#check Single.product_log
#print axioms Single.product_log
#check Single.product_lt_iff
#print axioms Single.product_lt_iff
#check Single.product_lt
#print axioms Single.product_lt
#check Single.product_iff_rh
#print axioms Single.product_iff_rh

-- SingleCriterion
#check Single.VonKoch
#print axioms Single.VonKoch
#check Single.rh_iff_von_koch
#print axioms Single.rh_iff_von_koch
#check Single.sign_iff_von_koch
#print axioms Single.sign_iff_von_koch
#check Single.primeSum_iff_von_koch
#print axioms Single.primeSum_iff_von_koch
#check Single.product_iff_von_koch
#print axioms Single.product_iff_von_koch

-- FromPrimes
#check FromPrimes.theta_negative
#print axioms FromPrimes.theta_negative
#check FromPrimes.theta_saving
#print axioms FromPrimes.theta_saving
#check FromPrimes.primeSum_lt
#print axioms FromPrimes.primeSum_lt
#check FromPrimes.primeSum_saving
#print axioms FromPrimes.primeSum_saving
#check FromPrimes.sample_gap
#print axioms FromPrimes.sample_gap
#check FromPrimes.product_lt
#print axioms FromPrimes.product_lt

-- Curvature
#check Single.moment
#print axioms Single.moment
#check Single.harmonic
#print axioms Single.harmonic
#check Single.curvature
#print axioms Single.curvature
#check Single.curvature_eq
#print axioms Single.curvature_eq
#check Single.moment_eq
#print axioms Single.moment_eq

-- Difference
#check Single.difference
#print axioms Single.difference
#check Single.difference_bound
#print axioms Single.difference_bound
#check Single.inverse_bound
#print axioms Single.inverse_bound
#check Single.Contracts
#print axioms Single.Contracts
#check Single.difference_big_iff
#print axioms Single.difference_big_iff
#check Single.difference_little_iff
#print axioms Single.difference_little_iff
#check Single.scale
#print axioms Single.scale
#check Single.scale_ratio
#print axioms Single.scale_ratio
#check Single.scale_contracts
#print axioms Single.scale_contracts

-- MomentError
#check Single.bias
#print axioms Single.bias
#check Single.observed
#print axioms Single.observed
#check Single.observed_eq
#print axioms Single.observed_eq
#check Single.bias_theta_signed
#print axioms Single.bias_theta_signed
#check Single.bias_theta
#print axioms Single.bias_theta
#check Single.bias_psi
#print axioms Single.bias_psi
#check Single.large_x
#print axioms Single.large_x
#check Single.bias_count
#print axioms Single.bias_count
#check Single.bias_bound
#print axioms Single.bias_bound
#check Single.bias_zero
#print axioms Single.bias_zero

-- Readout
#check Single.estimate
#print axioms Single.estimate
#check Single.telescope
#print axioms Single.telescope
#check Single.far_error
#print axioms Single.far_error
#check Single.reconstruct
#print axioms Single.reconstruct
#check Single.depth
#print axioms Single.depth
#check Single.depth_spec
#print axioms Single.depth_spec

-- Observation
#check Single.bias_relative
#print axioms Single.bias_relative
#check Single.relative
#print axioms Single.relative
#check Single.residual_bound
#print axioms Single.residual_bound
#check Single.observed_big_iff
#print axioms Single.observed_big_iff
#check Single.observed_little_iff
#print axioms Single.observed_little_iff

-- ObservationOscillation
#check Single.iteratedLog
#print axioms Single.iteratedLog
#check Single.littlewoodScale
#print axioms Single.littlewoodScale
#check Single.iteratedLog_limit
#print axioms Single.iteratedLog_limit
#check Single.littlewood_ratio
#print axioms Single.littlewood_ratio
#check Single.transfer_excursion
#print axioms Single.transfer_excursion
#check Single.observed_oscillation
#print axioms Single.observed_oscillation
#check Single.observed_unbounded
#print axioms Single.observed_unbounded

-- FromPrimes
#check FromPrimes.reconstruct
#print axioms FromPrimes.reconstruct
#check FromPrimes.observed_big_iff
#print axioms FromPrimes.observed_big_iff
#check FromPrimes.observed_little_iff
#print axioms FromPrimes.observed_little_iff
#check FromPrimes.observed_oscillation
#print axioms FromPrimes.observed_oscillation
#check FromPrimes.observed_unbounded
#print axioms FromPrimes.observed_unbounded

-- ShortMoments
#check Single.primes_mono
#print axioms Single.primes_mono
#check Single.moment_mono
#print axioms Single.moment_mono
#check Single.short_moment
#print axioms Single.short_moment

-- Divided
#check Single.divided
#print axioms Single.divided
#check Single.triple
#print axioms Single.triple
#check Single.divided_add
#print axioms Single.divided_add
#check Single.triple_sub
#print axioms Single.triple_sub
#check Single.divided_bounds
#print axioms Single.divided_bounds
#check Single.kernel
#print axioms Single.kernel
#check Single.triple_bounds
#print axioms Single.triple_bounds
#check Single.triple_exact
#print axioms Single.triple_exact
#check Single.triple_scale
#print axioms Single.triple_scale
#check Single.baseSum
#print axioms Single.baseSum
#check Single.baseSum_eq
#print axioms Single.baseSum_eq
#check Single.primeSum_sub
#print axioms Single.primeSum_sub
#check Single.triple_primeSum
#print axioms Single.triple_primeSum
#check Single.triple_sum
#print axioms Single.triple_sum
#check Single.triple_sandwich
#print axioms Single.triple_sandwich

-- SquareWindow
#check Single.squareValues
#print axioms Single.squareValues
#check Single.squareTriple
#print axioms Single.squareTriple
#check Single.firstIndex
#print axioms Single.firstIndex
#check Single.squareRead
#print axioms Single.squareRead
#check Single.firstIndex_bounds
#print axioms Single.firstIndex_bounds
#check Single.squareTriple_eq
#print axioms Single.squareTriple_eq
#check Single.square_nodes
#print axioms Single.square_nodes
#check Single.short_triple
#print axioms Single.short_triple
#check Single.square_bound
#print axioms Single.square_bound

-- SquarePrecision
#check Single.squareRead_sub
#print axioms Single.squareRead_sub
#check Single.squareRead_upper
#print axioms Single.squareRead_upper
#check Single.squareRead_lower
#print axioms Single.squareRead_lower
#check Single.Accurate
#print axioms Single.Accurate
#check Single.exact_data
#print axioms Single.exact_data
#check Single.data_error
#print axioms Single.data_error
#check Single.accurate_bound
#print axioms Single.accurate_bound

-- SquareRecovery
#check Single.squareEstimate
#print axioms Single.squareEstimate
#check Single.sum_error
#print axioms Single.sum_error
#check Single.square_telescope
#print axioms Single.square_telescope
#check Single.square_reconstruct
#print axioms Single.square_reconstruct
#check Single.one_triple
#print axioms Single.one_triple

-- OneSided
#check Single.hidden_of_upper
#print axioms Single.hidden_of_upper

-- MomentTransform
#check Single.pulse
#print axioms Single.pulse
#check Single.traceMoment
#print axioms Single.traceMoment
#check Single.pulse_zero
#print axioms Single.pulse_zero
#check Single.pulse_measurable
#print axioms Single.pulse_measurable
#check Single.pulse_bound
#print axioms Single.pulse_bound
#check Single.traceMoment_eq
#print axioms Single.traceMoment_eq
#check Single.traceMoment_measurable
#print axioms Single.traceMoment_measurable
#check Single.traceMoment_bound
#print axioms Single.traceMoment_bound
#check Single.traceMoment_zero
#print axioms Single.traceMoment_zero
#check Single.laplace_pulse
#print axioms Single.laplace_pulse
#check Single.laplace_moment
#print axioms Single.laplace_moment
#check Single.momentMultiplier
#print axioms Single.momentMultiplier
#check Single.momentMultiplier_eq
#print axioms Single.momentMultiplier_eq
#check Single.momentMultiplier_analytic
#print axioms Single.momentMultiplier_analytic
#check Single.momentMultiplier_visible
#print axioms Single.momentMultiplier_visible
#check Single.momentChange
#print axioms Single.momentChange
#check Single.momentChange_eq
#print axioms Single.momentChange_eq
#check Single.laplace_change
#print axioms Single.laplace_change
#check Single.zero_free_change
#print axioms Single.zero_free_change
#check Single.difference_strip
#print axioms Single.difference_strip

-- ChangeRates
#check Single.Reads
#print axioms Single.Reads
#check Single.stripScale
#print axioms Single.stripScale
#check Single.errorScale
#print axioms Single.errorScale
#check Single.strip_half
#print axioms Single.strip_half
#check Single.error_half
#print axioms Single.error_half
#check Single.strip_pos
#print axioms Single.strip_pos
#check Single.strip_eq
#print axioms Single.strip_eq
#check Single.strip_ratio
#print axioms Single.strip_ratio
#check Single.strip_contracts
#print axioms Single.strip_contracts
#check Single.strip_unit
#print axioms Single.strip_unit
#check Single.strip_simple
#print axioms Single.strip_simple
#check Single.strip_little
#print axioms Single.strip_little
#check Single.root_cost
#print axioms Single.root_cost
#check Single.Reads.big
#print axioms Single.Reads.big
#check Single.Reads.little
#print axioms Single.Reads.little
#check Single.Reads.strip
#print axioms Single.Reads.strip
#check Single.Reads.quasi
#print axioms Single.Reads.quasi
#check Single.difference_reads
#print axioms Single.difference_reads
#check Single.observed_reads
#print axioms Single.observed_reads

-- PrimeRates
#check Single.integral_of_psi_big
#print axioms Single.integral_of_psi_big
#check Single.relative_big
#print axioms Single.relative_big
#check Single.relative_little
#print axioms Single.relative_little
#check Single.strip_residual
#print axioms Single.strip_residual
#check Single.strip_zero
#print axioms Single.strip_zero
#check Single.bias_of_psi
#print axioms Single.bias_of_psi
#check Single.strip_psi
#print axioms Single.strip_psi
#check Single.strip_bias_zero
#print axioms Single.strip_bias_zero
#check Single.Reads.big_iff
#print axioms Single.Reads.big_iff
#check Single.Reads.little_iff
#print axioms Single.Reads.little_iff
#check Single.Reads.one_sided_iff
#print axioms Single.Reads.one_sided_iff

-- AbelRates
#check Single.error_pos
#print axioms Single.error_pos
#check Single.error_deriv
#print axioms Single.error_deriv
#check Single.error_previous
#print axioms Single.error_previous
#check Single.error_previous_little
#print axioms Single.error_previous_little
#check Single.right_integral_rate
#print axioms Single.right_integral_rate
#check Single.countError
#print axioms Single.countError
#check Single.abelError
#print axioms Single.abelError
#check Single.abelError_eq
#print axioms Single.abelError_eq
#check Single.abel_right
#print axioms Single.abel_right
#check Single.abel_of_theta
#print axioms Single.abel_of_theta
#check Single.abel_of_count
#print axioms Single.abel_of_count
#check Single.count_theta_big_iff
#print axioms Single.count_theta_big_iff
#check Single.count_theta_little_iff
#print axioms Single.count_theta_little_iff
#check Single.prime_count_big_iff
#print axioms Single.prime_count_big_iff
#check Single.prime_count_little_iff
#print axioms Single.prime_count_little_iff

-- SquareCriteria
#check Single.square_reads
#print axioms Single.square_reads
#check Single.prime_power_cost
#print axioms Single.prime_power_cost
#check Single.Reads.theta_big_iff
#print axioms Single.Reads.theta_big_iff
#check Single.Reads.theta_little_iff
#print axioms Single.Reads.theta_little_iff
#check Single.Reads.count_big_iff
#print axioms Single.Reads.count_big_iff
#check Single.Reads.count_little_iff
#print axioms Single.Reads.count_little_iff
#check Single.square_iff_von_koch
#print axioms Single.square_iff_von_koch

-- ReadOscillation
#check Single.Reads.spikes_of_zero
#print axioms Single.Reads.spikes_of_zero
#check Single.Reads.oscillation
#print axioms Single.Reads.oscillation
#check Single.Reads.unbounded
#print axioms Single.Reads.unbounded

-- NoisyPowers
#check Single.Near
#print axioms Single.Near
#check Single.powers_grow
#print axioms Single.powers_grow
#check Single.Near.strict
#print axioms Single.Near.strict
#check Single.Near.rh
#print axioms Single.Near.rh
#check Single.Near.sign_iff
#print axioms Single.Near.sign_iff
#check Single.Accurate.near
#print axioms Single.Accurate.near
#check Single.Accurate.sign_iff
#print axioms Single.Accurate.sign_iff
#check Single.reversed_sign
#print axioms Single.reversed_sign

-- Multiplier
#check Single.laplace_translate_right
#print axioms Single.laplace_translate_right

-- SingleWindow
#check Single.accumulate_eq_right
#print axioms Single.accumulate_eq_right

-- SingleTransform
#check Single.laplace_accumulate
#print axioms Single.laplace_accumulate

-- ObservationOscillation
#check Single.difference_oscillation
#print axioms Single.difference_oscillation

-- FromPrimes
#check FromPrimes.square_reconstruct
#print axioms FromPrimes.square_reconstruct
#check FromPrimes.one_triple
#print axioms FromPrimes.one_triple
#check FromPrimes.square_majorant
#print axioms FromPrimes.square_majorant
#check FromPrimes.near_strict
#print axioms FromPrimes.near_strict
#check FromPrimes.reversed_sign
#print axioms FromPrimes.reversed_sign

-- PrimePowers
#check Single.power_residual
#print axioms Single.power_residual
#check Single.integrated_powers
#print axioms Single.integrated_powers
#check Single.riesz_powers
#print axioms Single.riesz_powers

-- ZeroWaves
#check Single.countable_indices
#print axioms Single.countable_indices
#check Single.phase
#print axioms Single.phase
#check Single.phase_norm
#print axioms Single.phase_norm
#check Single.phase_add
#print axioms Single.phase_add
#check Single.phase_sub
#print axioms Single.phase_sub
#check Single.phase_continuous
#print axioms Single.phase_continuous
#check Single.ordinate
#print axioms Single.ordinate
#check Single.waveCoeff
#print axioms Single.waveCoeff
#check Single.wave
#print axioms Single.wave
#check Single.waveCoeff_norm
#print axioms Single.waveCoeff_norm
#check Single.waveCoeff_summable
#print axioms Single.waveCoeff_summable
#check Single.wave_summable
#print axioms Single.wave_summable
#check Single.wave_continuous
#print axioms Single.wave_continuous
#check Single.zero_square_mass
#print axioms Single.zero_square_mass
#check Single.wave_bound
#print axioms Single.wave_bound
#check Single.zero_split
#print axioms Single.zero_split
#check Single.primitive_wave
#print axioms Single.primitive_wave
#check Single.riesz_expansion
#print axioms Single.riesz_expansion
#check Single.leading
#print axioms Single.leading
#check Single.leading_continuous
#print axioms Single.leading_continuous
#check Single.power_decay
#print axioms Single.power_decay
#check Single.derivative_expansion
#print axioms Single.derivative_expansion

-- GapExpansion
#check Single.scaled
#print axioms Single.scaled
#check Single.shape
#print axioms Single.shape
#check Single.profile
#print axioms Single.profile
#check Single.cube
#print axioms Single.cube
#check Single.scaled_log
#print axioms Single.scaled_log
#check Single.cube_pos
#print axioms Single.cube_pos
#check Single.rate_continuous
#print axioms Single.rate_continuous
#check Single.shape_continuous
#print axioms Single.shape_continuous
#check Single.density
#print axioms Single.density
#check Single.density_continuous
#print axioms Single.density_continuous
#check Single.scaled_integral
#print axioms Single.scaled_integral
#check Single.exponential_area
#print axioms Single.exponential_area
#check Single.leading_shift
#print axioms Single.leading_shift
#check Single.gap_expansion
#print axioms Single.gap_expansion
#check Single.gap_squeeze
#print axioms Single.gap_squeeze
#check Single.profile_lt_scaled
#print axioms Single.profile_lt_scaled
#check Single.gap_tends_zero
#print axioms Single.gap_tends_zero
#check Single.profile_bounds
#print axioms Single.profile_bounds

-- GapSeries
#check Single.baseLevel
#print axioms Single.baseLevel
#check Single.exponentAt
#print axioms Single.exponentAt
#check Single.factor
#print axioms Single.factor
#check Single.gapCoeff
#print axioms Single.gapCoeff
#check Single.exponentAt_re
#print axioms Single.exponentAt_re
#check Single.exponentAt_ne
#print axioms Single.exponentAt_ne
#check Single.factor_ne
#print axioms Single.factor_ne
#check Single.gapCoeff_ne
#print axioms Single.gapCoeff_ne
#check Single.phase_conj
#print axioms Single.phase_conj
#check Single.wave_real
#print axioms Single.wave_real
#check Single.integrate_series
#print axioms Single.integrate_series
#check Single.shift_phase
#print axioms Single.shift_phase
#check Single.integrate_phase
#print axioms Single.integrate_phase
#check Single.factor_bound
#print axioms Single.factor_bound
#check Single.gapCoeff_summable
#print axioms Single.gapCoeff_summable
#check Single.mean_integral
#print axioms Single.mean_integral
#check Single.profile_series
#print axioms Single.profile_series
#check Single.profile_continuous
#print axioms Single.profile_continuous

-- GapRecurrence
#check Single.phase_return
#print axioms Single.phase_return
#check Single.profile_tendsto
#print axioms Single.profile_tendsto
#check Single.powerIndex
#print axioms Single.powerIndex
#check Single.powerIndex_tendsto
#print axioms Single.powerIndex_tendsto
#check Single.rounding_zero
#print axioms Single.rounding_zero
#check Single.powerGap
#print axioms Single.powerGap
#check Single.powerGap_eq
#print axioms Single.powerGap_eq
#check Single.power_return
#print axioms Single.power_return

-- GapThreshold
#check Single.threshold
#print axioms Single.threshold
#check Single.Stable
#print axioms Single.Stable
#check Single.profile_bdd
#print axioms Single.profile_bdd
#check Single.threshold_le
#print axioms Single.threshold_le
#check Single.threshold_bounds
#print axioms Single.threshold_bounds
#check Single.threshold_pos
#print axioms Single.threshold_pos
#check Single.threshold_strict
#print axioms Single.threshold_strict
#check Single.le_threshold_of_margin
#print axioms Single.le_threshold_of_margin
#check Single.margin_iff
#print axioms Single.margin_iff
#check Single.upperData
#print axioms Single.upperData
#check Single.upperData_near
#print axioms Single.upperData_near
#check Single.upperData_sign
#print axioms Single.upperData_sign
#check Single.stable_iff
#print axioms Single.stable_iff
#check Single.above_threshold
#print axioms Single.above_threshold

-- GapFourier
#check Single.fourier
#print axioms Single.fourier
#check Single.phaseMean
#print axioms Single.phaseMean
#check Single.atom
#print axioms Single.atom
#check Single.centered
#print axioms Single.centered
#check Single.phase_diff
#print axioms Single.phase_diff
#check Single.phaseMean_bound
#print axioms Single.phaseMean_bound
#check Single.phaseMean_zero
#print axioms Single.phaseMean_zero
#check Single.phaseMean_decay
#print axioms Single.phaseMean_decay
#check Single.phaseMean_limit
#print axioms Single.phaseMean_limit
#check Single.atom_summable
#print axioms Single.atom_summable
#check Single.atom_zero
#print axioms Single.atom_zero
#check Single.fourier_series
#print axioms Single.fourier_series
#check Single.fourier_profile
#print axioms Single.fourier_profile
#check Single.singleAtom
#print axioms Single.singleAtom
#check Single.atom_mult
#print axioms Single.atom_mult
#check Single.atom_ne
#print axioms Single.atom_ne
#check Single.atom_iff_zero
#print axioms Single.atom_iff_zero

-- GapRegularity
#check Single.phase_lip
#print axioms Single.phase_lip
#check Single.factor_times_height
#print axioms Single.factor_times_height
#check Single.slopeBound
#print axioms Single.slopeBound
#check Single.slopeBound_pos
#print axioms Single.slopeBound_pos
#check Single.profile_lip
#print axioms Single.profile_lip
#check Single.heightBound
#print axioms Single.heightBound
#check Single.centered_bound
#print axioms Single.centered_bound
#check Single.twisted_lip
#print axioms Single.twisted_lip

-- GapGrid
#check Single.gridTime
#print axioms Single.gridTime
#check Single.block
#print axioms Single.block
#check Single.project
#print axioms Single.project
#check Single.gridTime_ge
#print axioms Single.gridTime_ge
#check Single.block_bound
#print axioms Single.block_bound
#check Single.project_bound
#print axioms Single.project_bound
#check Single.block_integral
#print axioms Single.block_integral
#check Single.heightBound_nonneg
#print axioms Single.heightBound_nonneg
#check Single.project_integral
#print axioms Single.project_integral
#check Single.project_profile
#print axioms Single.project_profile

-- GapResolution
#check Single.Separated
#print axioms Single.Separated
#check Single.isolated
#print axioms Single.isolated
#check Single.mass_bound
#print axioms Single.mass_bound
#check Single.frequency_error
#print axioms Single.frequency_error
#check Single.resolution
#print axioms Single.resolution
#check Single.grid_error
#print axioms Single.grid_error

-- SampleSpectrum
#check Single.powerValues
#print axioms Single.powerValues
#check Single.signal
#print axioms Single.signal
#check Single.measurement
#print axioms Single.measurement
#check Single.discrepancy
#print axioms Single.discrepancy
#check Single.noise
#print axioms Single.noise
#check Single.roundCost
#print axioms Single.roundCost
#check Single.roundCost_pos
#print axioms Single.roundCost_pos
#check Single.rounding_error
#print axioms Single.rounding_error
#check Single.signal_noise
#print axioms Single.signal_noise
#check Single.measurement_noise
#print axioms Single.measurement_noise
#check Single.measurement_error
#print axioms Single.measurement_error
#check Single.measure_limit
#print axioms Single.measure_limit
#check Single.noise_limit
#print axioms Single.noise_limit
#check Single.exact_noise
#print axioms Single.exact_noise
#check Single.detect
#print axioms Single.detect

-- MeasuredOrder
#check Single.critical
#print axioms Single.critical
#check Single.critical_re
#print axioms Single.critical_re
#check Single.critical_im
#print axioms Single.critical_im
#check Single.unit_response
#print axioms Single.unit_response
#check Single.support_order
#print axioms Single.support_order
#check Single.atom_order
#print axioms Single.atom_order
#check Single.measuredOrder
#print axioms Single.measuredOrder
#check Single.recover_integer
#print axioms Single.recover_integer
#check Single.order_test
#print axioms Single.order_test
#check Single.order_stable
#print axioms Single.order_stable
#check Single.order_eventually
#print axioms Single.order_eventually
#check Single.order_exact
#print axioms Single.order_exact
#check Single.Accurate.order
#print axioms Single.Accurate.order

-- GapRange
#check Single.excess
#print axioms Single.excess
#check Single.fourier_excess
#print axioms Single.fourier_excess
#check Single.excess_mean
#print axioms Single.excess_mean
#check Single.excess_norm
#print axioms Single.excess_norm
#check Single.threshold_atom
#print axioms Single.threshold_atom
#check Single.threshold_lt_average
#print axioms Single.threshold_lt_average

-- FromPrimes
#check FromPrimes.gap_expansion
#print axioms FromPrimes.gap_expansion
#check FromPrimes.power_return
#print axioms FromPrimes.power_return
#check FromPrimes.stable_iff
#print axioms FromPrimes.stable_iff
#check FromPrimes.threshold_strict
#print axioms FromPrimes.threshold_strict
#check FromPrimes.threshold_bounds
#print axioms FromPrimes.threshold_bounds
#check FromPrimes.threshold_atom
#print axioms FromPrimes.threshold_atom
#check FromPrimes.measurement_error
#print axioms FromPrimes.measurement_error
#check FromPrimes.atom_order
#print axioms FromPrimes.atom_order
#check FromPrimes.detect
#print axioms FromPrimes.detect
#check FromPrimes.order_test
#print axioms FromPrimes.order_test
#check FromPrimes.order_stable
#print axioms FromPrimes.order_stable
#check FromPrimes.order_exact
#print axioms FromPrimes.order_exact
#check FromPrimes.square_order
#print axioms FromPrimes.square_order

-- FromPrimes
#check Spectrum.physical_energy
#print axioms Spectrum.physical_energy

-- PowerMoments
#check Masks.moment
#print axioms Masks.moment
#check Masks.eliminate
#print axioms Masks.eliminate
#check Masks.moment_bound
#print axioms Masks.moment_bound
#check Masks.some_moment
#print axioms Masks.some_moment

-- ScaledTests
#check Masks.scale
#print axioms Masks.scale
#check Masks.node
#print axioms Masks.node
#check Masks.mask_moment
#print axioms Masks.mask_moment
#check Masks.indices
#print axioms Masks.indices
#check Masks.mask_lower
#print axioms Masks.mask_lower
#check Masks.uniform_lower
#print axioms Masks.uniform_lower
#check Masks.survives
#print axioms Masks.survives
#check Masks.powers_iff_quasi
#print axioms Masks.powers_iff_quasi
#check Masks.powers_iff_count
#print axioms Masks.powers_iff_count
#check Masks.powers_iff_rh
#print axioms Masks.powers_iff_rh

-- GenericTests
#check Masks.blind
#print axioms Masks.blind
#check Masks.blind_countable
#print axioms Masks.blind_countable
#check Masks.mask_scale
#print axioms Masks.mask_scale
#check Masks.lost
#print axioms Masks.lost
#check Masks.lost_countable
#print axioms Masks.lost_countable
#check Masks.generic_pair
#print axioms Masks.generic_pair
#check Masks.stripZeros
#print axioms Masks.stripZeros
#check Masks.strip_countable
#print axioms Masks.strip_countable
#check Masks.generic_scales
#print axioms Masks.generic_scales
#check Masks.scale_in_interval
#print axioms Masks.scale_in_interval
#check Masks.generic_iff_quasi
#print axioms Masks.generic_iff_quasi
#check Masks.generic_iff_count
#print axioms Masks.generic_iff_count

-- TiltedPair
#check Masks.point
#print axioms Masks.point
#check Masks.point_value
#print axioms Masks.point_value
#check Masks.point_iff_count
#print axioms Masks.point_iff_count
#check Masks.tilted
#print axioms Masks.tilted
#check Masks.tilt_identity
#print axioms Masks.tilt_identity
#check Masks.tilt_zero
#print axioms Masks.tilt_zero
#check Masks.tilt_line
#print axioms Masks.tilt_line
#check Masks.tilt_example
#print axioms Masks.tilt_example
#check Masks.tilted_iff_count
#print axioms Masks.tilted_iff_count

-- Spectrum
#check Spectrum.phase_cpow
#print axioms Spectrum.phase_cpow

-- LowZeros
#check Spectrum.completion_order
#print axioms Spectrum.completion_order
#check Spectrum.order_reflect
#print axioms Spectrum.order_reflect
#check Spectrum.shellWeight
#print axioms Spectrum.shellWeight
#check Spectrum.diagonal_eq
#print axioms Spectrum.diagonal_eq
#check Spectrum.allowance
#print axioms Spectrum.allowance
#check Spectrum.diagonal_le
#print axioms Spectrum.diagonal_le

-- ZeroTail
#check Spectrum.weighted_dyadic_energy
#print axioms Spectrum.weighted_dyadic_energy
#check Spectrum.shell_subset
#print axioms Spectrum.shell_subset

-- LargeValues
#check Spectrum.joint_bounded
#print axioms Spectrum.joint_bounded
