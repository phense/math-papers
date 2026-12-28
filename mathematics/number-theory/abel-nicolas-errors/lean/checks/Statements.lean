-- SPDX-License-Identifier: CC-BY-4.0
import AbelNicolasErrors.Results

/-! Compare the expanded formulas, without importing either closed application. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.sorry true
set_option warningAsError true

open MathPapers MathPapers.AbelNicolas MathPapers.SignedAbel
open Real MeasureTheory Filter Asymptotics ProbabilityTheory
open Complex (ZetaZeroSupport zetaZeroMult)
open scoped Topology Interval

#check results_of_rh
#check weighted_identity
#check past_identity
#check short_windows_fail
#check joint_distribution
#check lag_derivative

example (u : ℝ) : X u = u^2 / exp (u/2) *
    ((⌊exp u⌋₊.primeCounting:ℝ) - (∫ t in (2:ℝ)..exp u, 1/log t) -
      (Chebyshev.theta (exp u) - exp u)/u) + 2 := by
  rw [counting_formula,TauCeti.Real.logIntegral_def]
  simp only [one_div]

example (u : ℝ) : Y u = exp (u/2)*u *
    (log (∏ p ∈ (Finset.Icc 1 ⌊exp u⌋₊).filter Nat.Prime, (1 - 1/(p:ℝ)))⁻¹ -
      eulerMascheroniConstant - log (log (Chebyshev.theta (exp u)))) - 2 := by
  rw [product_formula,EulerProduct.mertensGenProd_one_eq_prod_prime]

example (rh : RiemannHypothesis) (u : ℝ) :
    HasSum (fun ρ : ZetaZeroSupport ↦ (-(zetaZeroMult ρ:ℂ) / (ρ:ℂ)^2) *
      Complex.exp ((((ρ:ℂ).im*u:ℝ):ℂ)*Complex.I)) (abel (orbit u):ℂ) := by
  refine (abel_sum rh _).congr_fun fun ρ ↦ ?_
  rw [character_freq ρ u,frequency_one,VonKochPrimeError.Single.phase,a,amplitude]
  ring

example (rh : RiemannHypothesis) (u : ℝ) :
    HasSum (fun ρ : ZetaZeroSupport ↦ (((zetaZeroMult ρ:ℝ) / ‖(ρ:ℂ)‖^2:ℝ):ℂ) *
      Complex.exp ((((ρ:ℂ).im*u:ℝ):ℂ)*Complex.I)) (nicolas (orbit u):ℂ) := by
  refine (nicolas_sum rh _).congr_fun fun ρ ↦ ?_
  rw [character_freq ρ u,frequency_one,VonKochPrimeError.Single.phase,c]

example (rh : RiemannHypothesis) :
    (fun u ↦ Y u - (X u - ∫ t in Set.Ioi (0:ℝ), exp (-(t/2)) * X (u+t)))
      =O[atTop] (fun u : ℝ ↦ u⁻¹) := by
  simpa only [recovery,kernel,one_mul,neg_mul,one_div,mul_comm (2:ℝ)⁻¹,← div_eq_mul_inv]
    using forward_rate rh

example (rh : RiemannHypothesis) (u : ℝ) :
    abel (orbit u) = nicolas (orbit u) -
      ∫ t in Set.Ioi (0:ℝ), exp (-(t/2)) * nicolas (orbit (u-t)) := by
  simpa only [recovery,kernel,Function.comp_apply,neg_mul,one_mul,one_div,
    mul_comm (2:ℝ)⁻¹,← div_eq_mul_inv,sub_eq_add_neg] using (profile_recovery rh u).2

example (rh : RiemannHypothesis) {s : ℝ} (hs : log 3 ≤ s) :
    ∀ᶠ u in atTop, |X u - (2 + u/(u+1)*(Y u+2) - u^2 * exp (-(u/2)) *
      ∫ v in s..u, exp (v/2)/(v+1)^2 * (Y v+2))| ≤ 25*u^5*exp (-(u/2)) :=
  past_bound rh hs

example (rh : RiemannHypothesis) {s : ℝ} (hs : log 3 ≤ s) {g : ℝ × ℝ → ℝ}
    (hg : Continuous g) :
    Tendsto (fun U ↦ (U-s)⁻¹ * ∫ u in s..U, g (X u,Y u)) atTop
      (𝓝 (∫ z, g (abel z,nicolas z) ∂haarK)) := by
  have ht := AbelNicolas.joint_mean rh hs (h := 0) (by simpa using hs) hg
  rw [jointLaw,law_integral (model_cont rh 0) hg] at ht
  change Tendsto (averageFrom s (fun u ↦ g (X u,Y u))) atTop _
  simpa only [Function.comp_def,observations,modelPair,orbit_zero,one_mul,add_zero] using ht

example (rh : RiemannHypothesis) :
    covariance Prod.fst Prod.snd (jointLaw 0) /
      (√(variance Prod.fst (jointLaw 0)) * √(variance Prod.snd (jointLaw 0))) =
      1 - (∑' ρ : ZetaZeroSupport, (zetaZeroMult ρ:ℝ)^2 / ‖(ρ:ℂ)‖^6) /
        (2 * ∑' ρ : ZetaZeroSupport, (zetaZeroMult ρ:ℝ)^2 / ‖(ρ:ℂ)‖^4) :=
  correlation_zero rh

example (rh : RiemannHypothesis) (ρ : ZetaZeroSupport) :
    4 < ‖(ρ:ℂ)‖ ∧ 7/2 < |(ρ:ℂ).im| := ⟨zero_norm rh ρ,zero_ordinate rh ρ⟩

-- These checks must follow from the common conclusion alone, so both
-- applications cover the whole arithmetic domain and the general lag and cutoff.
example (r : Results) {s u : ℝ} (hs : log 3 ≤ s) (hu : s ≤ u) :
    IntegrableOn (fun t ↦ exp (-(t/2)) * (u / (u+t) * (X (u+t) - 2))) (Set.Ioi (0:ℝ)) ∧
    IntervalIntegrable (fun v ↦ exp (v/2) / (v+1)^2 * (Y v + 2)) volume s u ∧
    IntegrableOn (fun t ↦ exp (-(t/2)) * X (u+t)) (Set.Ioi (0:ℝ)) := by
  refine ⟨?_,r.past_integrable s u hs hu,?_⟩
  · simpa only [kernel,neg_mul,one_div,mul_comm (2:ℝ)⁻¹,← div_eq_mul_inv]
      using r.future_integrable u (hs.trans hu)
  · simpa only [kernel,neg_mul,one_div,mul_comm (2:ℝ)⁻¹,← div_eq_mul_inv]
      using r.forward_integrable u (hs.trans hu)

example (r : Results) (h : ℝ) :
    (∫ z, abel z * abel (orbit h * z) ∂haarK) =
      ∫ z, nicolas z * nicolas (orbit h * z) ∂haarK :=
  r.equal_autocovariance h

example (r : Results) (h : ℝ) :
    HasSum (fun ρ : ZetaZeroSupport ↦ ((zetaZeroMult ρ:ℝ) / ‖(ρ:ℂ)‖^2)^2 *
      ((1 - 1 / (2 * ‖(ρ:ℂ)‖^2)) * cos ((ρ:ℂ).im*h) +
        (ρ:ℂ).im / ‖(ρ:ℂ)‖^2 * sin ((ρ:ℂ).im*h))) (crossCov h) :=
  r.lag_formula h

example (r : Results) (L : ℝ → ℝ) (w : ℝ) (hc : ContinuousOn L (Set.Ici w))
    (ha : ∀ᶠ u in atTop, 0 ≤ L u ∧ L u ≤ u/2)
    (hd : Tendsto (fun u ↦ 2 * log u - L u) atTop atTop) :
    ¬ ((fun u ↦ window 1 (L u) X u - Y u) =O[atTop] (fun u : ℝ ↦ u⁻¹)) ∧
    ¬ ((fun u ↦ window (-1) (L u) Y u - X u) =O[atTop] (fun u : ℝ ↦ u⁻¹)) :=
  r.short_windows_fail L w ha hc hd
