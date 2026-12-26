module

public import SignedAbelRemainder.Core
public import VonKochPrimeError.PrimeTests

/-! # Closed arithmetic applications of the published Paper 02 prime test

The sole zero-location input here is MathPapers.VonKochPrimeError.rh_from_prime_sums.
The analytic results in Core have no dependency on this module.
-/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics ProbabilityTheory
open scoped Topology
namespace MathPapers.SignedAbel.FromPrimes
noncomputable section

open VonKochPrimeError (defect rh_from_prime_sums)

/-- The original prime-counting statistic and the complete fourth-root subtraction. -/
theorem counting :
    (∀ N : ℕ, 2 ≤ N →
      (fun x ↦ defect x - ∑ n ∈ Finset.Icc 2 N, T 2 n (log x))
        =O[atTop] (fun x : ℝ ↦ x ^ (1 / ((N:ℝ)+1)) / log x ^ 2)) ∧
    Tendsto (fun x : ℝ ↦ (log x)^2 / x^((1:ℝ)/4) *
      (defect x + I 2 2 (log x) + I 2 3 (log x) + Z 2 1 (log x)) -
      2 * A 0 (log x/2)) atTop (𝓝 0) :=
  ⟨fun _ hN ↦ defect_expansion rh_from_prime_sums hN,fourth_root rh_from_prime_sums⟩

theorem weighted_orders {r : ℝ} (hr : 0 < r) (c : ℝ) :
    (∀ N : ℕ, 2 ≤ N → (fun u ↦ D r c u - through r N u)
      =O[atTop] scale (speed (N+1)) r) ∧
    (∀ n : ℕ, 2 ≤ n → (fun u ↦ R r c n u - coeff n * A 0 (speed (n/2)*u))
      =O[atTop] (fun u : ℝ ↦ u⁻¹)) ∧
    (fun u ↦ u^r / exp (u/4) * (D r c u + I r 2 u + I r 3 u + Z r 1 u) -
      2 * A 0 (u/2)) =O[atTop] (fun u : ℝ ↦ u⁻¹) :=
  ⟨fun _ hN ↦ expansion rh_from_prime_sums hr c hN,
    fun _ hn ↦ profile_rate rh_from_prime_sums hr c hn,fourth_weighted rh_from_prime_sums hr c⟩

theorem first_pair :
    (∀ ν, HasLogLaw (pairPath 2 (2/b)) ν ↔ ν = law pair) ∧
    (0 < ∫ x, x.1 * x.2^2 ∂law pair) ∧
    (¬ IndepFun Prod.fst Prod.snd (law pair)) ∧
    (law pair).support ⊂ (range (observable 2) ×ˢ range (observable 4)) :=
  ⟨pair_law rh_from_prime_sums,pair_cubic_pos rh_from_prime_sums,
    pair_dependent rh_from_prime_sums,pair_support_strict rh_from_prime_sums⟩

variable {ι : Type*} [Fintype ι] {n : ι → ℕ}

theorem finite_family (hn : ∀ i, 2 ≤ n i) {r : ι → ℝ} (hr : ∀ i, 0 < r i) (c : ι → ℝ) :
    (∀ ν, HasLogLaw (path n r c) ν ↔ ν = law (vector n)) ∧
    (∀ g : (ι → ℝ) → ℝ, Continuous g →
      Tendsto (timeMean (g ∘ path n r c)) atTop (𝓝 (∫ x, g x ∂law (vector n)))) ∧
    (law (vector n)).support = range (vector n) ∧
    ∀ x, MapClusterPt x atTop (path n r c) ↔ x ∈ (law (vector n)).support :=
  ⟨joint_law rh_from_prime_sums hn hr c,fun _ hg ↦ joint_mean rh_from_prime_sums hn hr c hg,
    (joint_support rh_from_prime_sums n).1,joint_clusters rh_from_prime_sums hn hr c⟩

theorem moments (hn : ∀ i, 2 ≤ n i) :
    (∀ i, (∫ x, x i ∂law (vector n)) = 0) ∧
    (∀ i, variance (fun x ↦ x i) (law (vector n)) = coeff (n i) ^ 2 * diagonal) ∧
    (∀ i k, covariance (fun x ↦ x i) (fun x ↦ x k) (law (vector n)) =
      coeff (n i) * coeff (n k) * ∑' p, crossTerm (n i/2) (n k/2) p) ∧
    (Function.Injective n → (∀ i, coeff (n i) ≠ 0) → ∀ a : ι → ℝ, a ≠ 0 →
      0 < variance (fun x : ι → ℝ ↦ ∑ i, a i * x i) (law (vector n))) :=
  ⟨joint_expectation rh_from_prime_sums hn,joint_variance rh_from_prime_sums hn,
    joint_covariance rh_from_prime_sums hn,
    fun hi hc _ ha ↦ positive_definite rh_from_prime_sums hn hi hc ha⟩

end
end MathPapers.SignedAbel.FromPrimes
