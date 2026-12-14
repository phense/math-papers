module

public import VonKochPrimeError.Endpoint
public import VonKochPrimeError.SingleCriterion
public import VonKochPrimeError.Readout
public import VonKochPrimeError.Observation
public import VonKochPrimeError.ReadOscillation
public import VonKochPrimeError.MeasuredOrder
public import VonKochPrimeError.GapRange
public import VonKochPrimeError.Moments
public import VonKochPrimeError.PrimeTests

/-!
# Prime averages and their samples from the two-dilation comparison
-/

@[expose] public section
open Real Set Filter MeasureTheory Asymptotics
open scoped Topology

namespace MathPapers.VonKochPrimeError
noncomputable section
namespace FromPrimes
open Spectrum

theorem large_values :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ V : ℝ, 0 ≤ V →
      volume.real {x ∈ Set.Icc X (2*X) | V ≤ jointError x} ≤
        C * X * exp (-√(2*π*V)) :=
  Spectrum.large_values rh_from_prime_sums

theorem joint_moments :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ k : ℕ, 0 < k →
      IntegrableOn (fun x => jointError x^k) (Set.Icc X (2*X)) volume ∧
      ∫ x in Set.Icc X (2*X), jointError x^k ≤ C * X * (2*k).factorial / (2*π)^k :=
  Spectrum.joint_moments rh_from_prime_sums

theorem uniform_samples : UniformSamples :=
  uniform_of_rh rh_from_prime_sums

theorem unbounded_samples : ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 0 < P → TailEstimate P C :=
  tails_of_uniform (uniform_of_rh rh_from_prime_sums)

theorem signed_window :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      ∀ W : ℝ → ℝ, (∀ t, |W t| ≤ 1) → LipschitzWith 1 W →
      (∀ u ≤ log a, W u = 0) → W (log b) = 0 →
      |(∑ p ∈ ⌊b⌋₊.primesLE, log p * (W (log p) / p)) - (∫ s in log a..log b, W s)| ≤
        C / √a :=
  Spectrum.signed_window rh_from_prime_sums

/-- Johnston's integrated sign, including the first interval. -/
theorem theta_negative {x : ℝ} (hx : 2 < x) :
    (∫ t in (2:ℝ)..x, Chebyshev.theta t - t) < 0 :=
  Single.theta_negative rh_from_prime_sums hx

theorem theta_saving {x : ℝ} (hx : 4 ≤ x) :
    (∫ t in (2:ℝ)..x, Chebyshev.theta t - t) ≤ -(x*√x/10) :=
  Single.theta_integral_eq.trans_le (Single.theta_saving rh_from_prime_sums hx)

/-- No lower threshold for the strict inequality. -/
theorem primeSum_lt {q x : ℝ} (hq : 1 < q) (hx : 0 < x) :
    Single.primeSum q x < log q :=
  Single.primeSum_lt rh_from_prime_sums hq hx

theorem primeSum_saving {q x : ℝ} (hq : 1 < q) (hx : q ≤ x) :
    2/5 * (√q-1) ≤ √x * (log q - Single.primeSum q x) :=
  Single.primeSum_saving rh_from_prime_sums hq hx

theorem sample_gap {P t : ℝ} (hp : 0 ≤ P) (ht : 200000000 ≤ exp (t-P)) :
    2/5 * (exp (P/2) - 1) ≤ exp (t/2) * (P - Single.sample P t) ∧
    exp (t/2) * (P - Single.sample P t) ≤ 10 * (exp (P/2) - 1) :=
  Single.scaled_gap rh_from_prime_sums hp ht

theorem product_lt {q N : ℕ} (hq : 1 < q) (hn : 0 < N) :
    Single.primeProduct q N < Single.comparison q N :=
  Single.product_lt rh_from_prime_sums hq hn

/-- Three evaluations per scale recover the three errors to the
square root scale without a zero sum. -/
theorem reconstruct {q n : ℕ} (hq : 1 < q) {x c : ℝ} (hx : exp 120 ≤ x) (hc : |c| ≤ 2)
    (hn : log x^4 ≤ (q:ℝ)^n) :
    |Chebyshev.psi x - x - Single.estimate q n x| ≤ 3 * √x ∧
    |Chebyshev.theta x - x - Single.estimate q n x| ≤ 3 * √x ∧
    |((⌊x⌋₊.primeCounting:ℝ) - TauCeti.Real.logIntegral x - c)*log x -
      Single.estimate q n x| ≤ 3 * √x :=
  Single.reconstruct rh_from_prime_sums hq hx hc hn

theorem observed_big_iff {q : ℕ} (hq : 1 < q) {k : ℝ} (hk : 0 ≤ k) :
    Single.observed q =O[atTop] Single.scale k ↔
      (fun x => Chebyshev.psi x - x) =O[atTop] (fun x => √x * log x ^ k) :=
  Single.observed_big_iff rh_from_prime_sums hq hk

theorem observed_little_iff {q : ℕ} (hq : 1 < q) {k : ℝ} (hk : 0 < k) :
    Single.observed q =o[atTop] Single.scale k ↔
      (fun x => Chebyshev.psi x - x) =o[atTop] (fun x => √x * log x ^ k) :=
  Single.observed_little_iff rh_from_prime_sums hq hk

theorem observed_oscillation {q : ℕ} (hq : 1 < q) :
    ∃ c : ℝ, 0 < c ∧ (∃ᶠ x in atTop, c * Single.littlewoodScale x < Single.observed q x) ∧
      (∃ᶠ x in atTop, Single.observed q x < -(c * Single.littlewoodScale x)) :=
  Single.observed_oscillation rh_from_prime_sums hq

theorem observed_unbounded {q : ℕ} (hq : 1 < q) :
    ¬ Single.observed q =O[atTop] (fun x => 1/√x) :=
  Single.observed_unbounded rh_from_prime_sums hq

theorem square_reconstruct :
    ∃ B : ℝ, 0 < B ∧ ∀ {q M : ℝ} {F : ℕ → ℝ} {n : ℕ} {x c : ℝ},
      1 < q → 0 ≤ M → Single.Accurate q M F → exp 120 ≤ x → |c| ≤ 2 → log x^4 ≤ q^n →
      let K := 3+(B*(1+√q)+256*M)/(√q-1)
      |Chebyshev.psi x - x - Single.squareEstimate q F n x| ≤ K * √x ∧
      |Chebyshev.theta x - x - Single.squareEstimate q F n x| ≤ K * √x ∧
      |((⌊x⌋₊.primeCounting:ℝ) - TauCeti.Real.logIntegral x - c)*log x -
        Single.squareEstimate q F n x| ≤ K * √x :=
  Single.square_reconstruct rh_from_prime_sums

theorem one_triple :
    ∃ B : ℝ, 0 < B ∧ ∀ {q E : ℝ} {F : ℕ → ℝ} {x c : ℝ},
      exp 120 ≤ x → |c| ≤ 2 → log x^4 ≤ q →
      (∀ i : ℕ, Single.firstIndex (q*x) ≤ i → i ≤ Single.firstIndex (q*x)+2 →
        |F i - Single.squareValues q i| ≤ E) →
      let T := -x * Single.squareRead F (q*x)
      let R := B * √x + 256*E*q*x^2
      |Chebyshev.psi x - x - T| ≤ R ∧ |Chebyshev.theta x - x - T| ≤ R ∧
      |((⌊x⌋₊.primeCounting:ℝ) - TauCeti.Real.logIntegral x - c)*log x - T| ≤ R :=
  Single.one_triple rh_from_prime_sums

theorem square_majorant {q M : ℝ} {U : ℕ → ℝ}
    (hq : 1 < q) (hM : 0 ≤ M) (h : Single.Accurate q M U) :
    Single.squareRead U =O[atTop] (fun x => log x^2 / √x) := by
  have he := ((Single.square_reads hq hM h).big_iff hq (β := 1/2) le_rfl (by norm_num)
    (by norm_num : (0:ℝ) ≤ 2)).mpr (Single.strip_psi le_rfl (by norm_num)
      (quasiRiemannHypothesis_half_iff.mpr rh_from_prime_sums))
  rw [isBigO_congr EventuallyEq.rfl (Single.strip_half 2)] at he
  unfold Single.scale at he
  simpa only [Real.rpow_two] using he

theorem near_strict {q a C : ℝ} {U : ℕ → ℝ} (h : Single.Near q a C U)
    (hq : 1 < q) (ha : 0 < a) (hC : C < 2/5 * (√q-1)) :
    ∀ᶠ n in atTop, U n < log q :=
  h.strict hq ha hC rh_from_prime_sums

theorem reversed_sign {q a C : ℝ} (hq : 1 < q) (ha : 0 < a) (hC : 10 * (√q-1) < C) :
    ∃ U : ℕ → ℝ, Single.Near q a C U ∧ ∀ᶠ n in atTop, log q < U n :=
  Single.reversed_sign rh_from_prime_sums hq ha hC

theorem gap_expansion :
    ∃ B : ℝ, 0 < B ∧ ∀ P t : ℝ, 0 ≤ P → 2 ≤ exp (t-P) →
      |Single.scaled P t - Single.profile P t - Single.cube P * exp (-(1/6)*t)| ≤
        B * exp (-(1/30)*(t-P)) * (Single.cube P * exp (-(1/6)*t)) :=
  Single.gap_expansion rh_from_prime_sums

theorem power_return {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ ∀ q : ℝ, 1 < q →
      Tendsto (fun j => Single.powerGap q a (n j)) atTop (𝓝 (Single.profile (log q) t)) :=
  Single.power_return rh_from_prime_sums ha t

theorem stable_iff {q a C : ℝ} (hq : 1 < q) (ha : 0 < a) (hC : 0 ≤ C) :
    Single.Stable q a C ↔ C ≤ Single.threshold q :=
  (Single.stable_iff hq ha hC).trans (and_iff_right rh_from_prime_sums)

theorem threshold_strict {q : ℝ} (hq : 1 < q) :
    ∀ᶠ x in atTop, Single.threshold q < √x * (log q - Single.primeSum q x) :=
  Single.threshold_strict rh_from_prime_sums hq

theorem threshold_bounds {q : ℝ} (hq : 1 < q) :
    (8/3-4*Complex.ramanujanTau) * (√q-1) ≤ Single.threshold q ∧
    Single.threshold q < 8/3 * (√q-1) :=
  ⟨(Single.threshold_bounds rh_from_prime_sums hq).1,
    Single.threshold_lt_average rh_from_prime_sums hq⟩

theorem threshold_atom {q w : ℝ} (hq : 1 < q) (hw : w ≠ 0) :
    Single.threshold q + ‖Single.atom (log q) w‖ ≤ Single.baseLevel (log q) :=
  Single.threshold_atom rh_from_prime_sums hq hw

theorem measurement_error {q a : ℝ} (hq : 1 < q) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ (U : ℕ → ℝ) (w d : ℝ), 0 < d → Single.Separated w d →
      ‖Single.measurement q a U w n - Single.atom (log q) w‖ ≤ Single.noise q a U n +
        (Single.roundCost (log q) a + Single.resolution (log q) w d) / n :=
  Single.measurement_error rh_from_prime_sums hq ha

theorem atom_order {q : ℝ} (hq : 1 < q) (w : ℝ) :
    Single.atom (log q) w = (analyticOrderNatAt riemannZeta (Single.critical w):ℂ) *
      Single.singleAtom (log q) (Single.critical w) :=
  Single.atom_order rh_from_prime_sums (log_pos hq) w

theorem detect {q a : ℝ} {U : ℕ → ℝ} (hq : 1 < q) (ha : 0 < a)
    (hu : Tendsto (Single.noise q a U) atTop (𝓝 0)) (w : ℝ) :
    ¬ Tendsto (Single.measurement q a U w) atTop (𝓝 0) ↔ riemannZeta (1/2+w*Complex.I) = 0 :=
  Single.detect rh_from_prime_sums hq ha hu w

theorem order_test {q a : ℝ} (hq : 1 < q) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ (U : ℕ → ℝ) (w d : ℝ), 0 < d → Single.Separated w d →
      Single.noise q a U n + (Single.roundCost (log q) a + Single.resolution (log q) w d) / n <
        ‖Single.singleAtom (log q) (Single.critical w)‖ / 2 →
      Single.measuredOrder q a U w n = analyticOrderNatAt riemannZeta (Single.critical w) :=
  Single.order_test rh_from_prime_sums hq ha

theorem order_stable {q a w E : ℝ} {U : ℕ → ℝ} (hq : 1 < q) (ha : 0 < a)
    (he : E < ‖Single.singleAtom (log q) (Single.critical w)‖ / 2)
    (hu : ∀ᶠ n in atTop, Single.noise q a U n ≤ E) :
    ∀ᶠ n in atTop, Single.measuredOrder q a U w n =
      analyticOrderNatAt riemannZeta (Single.critical w) :=
  Single.order_stable rh_from_prime_sums hq ha he hu

theorem order_exact {q a : ℝ} (hq : 1 < q) (ha : 0 < a) (w : ℝ) :
    ∀ᶠ n in atTop, Single.measuredOrder q a (Single.powerValues q a) w n =
      analyticOrderNatAt riemannZeta (Single.critical w) :=
  Single.order_exact rh_from_prime_sums hq ha w

theorem square_order {q M : ℝ} {U : ℕ → ℝ} (h : Single.Accurate q M U)
    (hq : 1 < q) (w : ℝ) :
    ∀ᶠ n in atTop, Single.measuredOrder q 2 U w n =
      analyticOrderNatAt riemannZeta (Single.critical w) :=
  h.order rh_from_prime_sums hq w

end FromPrimes

end
end MathPapers.VonKochPrimeError
