-- SPDX-License-Identifier: CC-BY-4.0
module

public import AbelNicolasErrors.Cutoff
public import AbelNicolasErrors.Past

/-! # A common conclusion for the two choices of zero-location input -/

@[expose] public section
open Real MeasureTheory Filter Asymptotics
open scoped Topology Interval ComplexConjugate
namespace MathPapers.AbelNicolas
noncomputable section

open SignedAbel
open Complex (ZetaZeroSupport zetaZeroMult)
open VonKochPrimeError.Single (phase phase_norm phase_conj zero_square_mass)
open ProbabilityTheory

/-- Every arithmetic statement refers to the same X and Y. In particular
there are no free parameters for the spectral data or for the limiting law. -/
structure Results : Prop where
  counting : (fun u ↦ X u - abel (orbit u)) =O[atTop] (fun u : ℝ ↦ u⁻¹)
  product : (fun u ↦ Y u - nicolas (orbit u)) =O[atTop] (fun u : ℝ ↦ u⁻¹)
  profiles : ∀ z, HasSum (fun ρ ↦ a ρ * character ρ z) (abel z : ℂ) ∧
    HasSum (fun ρ ↦ (c ρ:ℂ) * character ρ z) (nicolas z : ℂ)
  phase_ratio : ∀ ρ, multiplier 1 (frequency 1 ρ) = -(ρ:ℂ) / (1 - (ρ:ℂ)) ∧
    ‖multiplier 1 (frequency 1 ρ)‖ = 1
  inverse : ∀ u, nicolas (orbit u) = recovery 1 (abel ∘ orbit) u ∧
    abel (orbit u) = recovery (-1) (nicolas ∘ orbit) u
  forward_integrable : ∀ u, log 3 ≤ u →
    IntegrableOn (fun t ↦ kernel t * X (u+t)) (Set.Ioi (0:ℝ))
  forward : (fun u ↦ Y u - recovery 1 X u) =O[atTop] (fun u : ℝ ↦ u⁻¹)
  future_integrable : ∀ u, log 3 ≤ u →
    IntegrableOn (fun t ↦ kernel t * (u / (u+t) * (X (u+t) - 2))) (Set.Ioi (0:ℝ))
  future : ∀ᶠ u in atTop, |Y u - weightedX u| ≤ 8 * u^4 * exp (-(u/2))
  past_integrable : ∀ s u, log 3 ≤ s → s ≤ u → IntervalIntegrable pastDensity volume s u
  past : ∀ s, log 3 ≤ s → ∀ᶠ u in atTop, |X u - weightedY s u| ≤ 25 * u^5 * exp (-(u/2))
  windows : ∀ r : ℝ, 0 ≤ r →
    (successful 1 (fun u ↦ r * log u) X Y ↔ 2 ≤ r) ∧
    (successful (-1) (fun u ↦ r * log u) Y X ↔ 2 ≤ r)
  short_windows_fail : ∀ (L : ℝ → ℝ) (w : ℝ), admissible L → ContinuousOn L (Set.Ici w) →
    Tendsto (fun u ↦ 2 * log u - L u) atTop atTop →
    ¬ successful 1 L X Y ∧ ¬ successful (-1) L Y X
  expectation : ∀ s h, log 3 ≤ s → log 3 ≤ s+h → ∀ g : ℝ × ℝ → ℝ, Continuous g →
    Tendsto (averageFrom s (g ∘ observations h)) atTop (𝓝 (∫ y, g y ∂jointLaw h))
  probability : ∀ s h, log 3 ≤ s → log 3 ≤ s+h → ∀ ν, LimitLaw s h ν ↔ ν = jointLaw h
  support : ∀ h, (jointLaw h).support = Set.range (modelPair h)
  centered : ∀ h, (∫ y, y.1 ∂jointLaw h) = 0 ∧ (∫ y, y.2 ∂jointLaw h) = 0
  variance_pair : ∀ h, variance Prod.fst (jointLaw h) = diagonal ∧
    variance Prod.snd (jointLaw h) = diagonal ∧ 0 < diagonal
  covariance : crossCov 0 = diagonal - sixth/2
  gap : 0 < sixth ∧ ∀ s, log 3 ≤ s →
    Tendsto (averageFrom s (fun u ↦ (X u - Y u)^2)) atTop (𝓝 sixth)
  value : correlation 0 = 1 - sixth / (2 * diagonal)
  bounds : 31/32 < correlation 0 ∧ 3953/4000 < correlation 0 ∧ correlation 0 < 1
  lag : ∀ h, HasSum (fun ρ ↦ crossMode ρ h) (crossCov h)
  lag_formula : ∀ h, HasSum (fun ρ : ZetaZeroSupport ↦ c ρ ^ 2 *
    ((1 - 1 / (2 * ‖(ρ:ℂ)‖^2)) * cos ((ρ:ℂ).im*h) +
      (ρ:ℂ).im / ‖(ρ:ℂ)‖^2 * sin ((ρ:ℂ).im*h))) (crossCov h)
  equal_autocovariance : ∀ h, (∫ z, abel z * abel (orbit h * z) ∂haarK) =
    ∫ z, nicolas z * nicolas (orbit h * z) ∂haarK
  derivative : HasDerivAt crossCov (diagonal - sixth/4) 0 ∧
    diagonal - sixth/4 = (diagonal + crossCov 0)/2 ∧ 0 < diagonal - sixth/4
  direction : ∀ᶠ h in 𝓝[≠] (0:ℝ), 0 < (correlation h - correlation 0) / h

private lemma b_lt_log_three : b < log 3 :=
  log_lt_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < 3)

theorem results_of_rh (rh : RiemannHypothesis) : Results where
  counting := abel_rate rh
  product := nicolas_rate rh
  profiles z := ⟨abel_sum rh z,nicolas_sum rh z⟩
  phase_ratio ρ := ⟨multiplier_forward rh ρ,multiplier_unit rh ρ⟩
  inverse := profile_recovery rh
  forward_integrable _ hu := future_X_int rh (b_lt_log_three.trans_le hu)
  forward := forward_rate rh
  future_integrable _ hu := weight_int rh (b_lt_log_three.trans_le hu)
  future := weighted_bound rh
  past_integrable _ _ hs hu := past_integrable rh (b_lt_log_three.le.trans hs) hu
  past _ hs := past_bound rh hs
  windows _ hr := sharp_windows rh hr
  short_windows_fail _ _ ha hc hd := short_windows_fail_of_deficit rh ha hc hd
  expectation _ _ hs hs' _ hg := joint_mean rh hs hs' hg
  probability _ _ hs hs' := joint_distribution rh hs hs'
  support := support_eq rh
  centered := means rh
  variance_pair := variances rh
  covariance := covariance_zero rh
  gap := ⟨(sixth_bounds rh).1,fun _ hs ↦ mean_square_gap rh hs⟩
  value := correlation_zero rh
  bounds := correlation_bounds rh
  lag := cross_series rh
  lag_formula := lag_formula rh
  equal_autocovariance := equal_autocovariance rh
  derivative := lag_derivative rh
  direction := lag_direction rh

end
end MathPapers.AbelNicolas
