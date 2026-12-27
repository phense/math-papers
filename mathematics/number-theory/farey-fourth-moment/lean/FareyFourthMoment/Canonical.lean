-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Core
public import PaperLib.NumberTheory.LSeries.RiemannHypothesis

/-!
# Separate instantiations using PaperLib's registered RH pillar

The dependency on the registered declaration remains visible to #print axioms.
The proof of that declaration is not part of this package.
-/

public section
noncomputable section
namespace FareyFourthMoment.Canonical
open MeasureTheory Set Filter Topology

theorem minor_sup :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ x ∈ Set.Icc (0 : ℝ) 1, Away N (H N) x →
      |Rat.fareyDiscrepancy N x| ≤ C * (N : ℝ) ^ (59/60 : ℝ) :=
  minor_sup_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

theorem minor_integral
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {E : ℕ → Set ℝ}
    (hE : ∀ᶠ N in atTop, MeasurableSet (E N) ∧ E N ⊆ Icc 0 1 ∧
      ∀ x ∈ E N, Away N (H N) x) :
    Tendsto (fun N ↦ mass N g (E N)) atTop (𝓝 0) :=
  minor_integral_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hg hE

theorem rest_limit
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun N ↦ mass N g (rest N)) atTop (𝓝 0) :=
  rest_limit_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hg

theorem profile_integrable :
    IntegrableOn (fun t ↦ F t ^ 4) (Ioi (0 : ℝ)) :=
  profile_integrable_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

theorem profile_pos : 0 < I :=
  profile_pos_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

theorem joint_error :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * ∫ x in arcs N, (U N x - model N x)^4) atTop (𝓝 0) :=
  joint_error_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

theorem paired_limit
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun N ↦ mass N g (Icc 0 1)) atTop (𝓝 (I * ∑' q, pair g q)) :=
  paired_limit_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hg

theorem interval_limit
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun N ↦ mass N g (Icc 0 1)) atTop
      (𝓝 (I * (g 0 + g 1) + 2 * I * ∑' k : ℕ, atom g (k+2))) :=
  interval_limit_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hg

theorem circle_limit
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) (h : g 0 = g 1) :
    Tendsto (fun N ↦ mass N g (Icc 0 1)) atTop (𝓝 (2 * I * ∑' q, atom g q)) :=
  circle_limit_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hg h

theorem periodic_limit
    {g : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g 1) :
    Tendsto (fun N ↦ mass N g (Icc 0 1)) atTop (𝓝 (2 * I * ∑' q, atom g q)) :=
  periodic_limit_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hg hp

theorem weak_interval :
    Tendsto source atTop (𝓝 intervalTarget) :=
  weak_interval_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

theorem weak_circle :
    Tendsto circleSource atTop (𝓝 circleTarget) :=
  weak_circle_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

theorem total_pos : 0 < C₄ :=
  total_pos_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

theorem total_limit :
    Tendsto (fun N : ℕ ↦ (∫ x in Icc (0 : ℝ) 1, Rat.fareyDiscrepancy N x ^ 4) / (N : ℝ)^3)
      atTop (𝓝 C₄) :=
  total_limit_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

theorem omitted_mass (Q : ℕ) :
    2 * I * (∑' q, weight q) - 2 * I * (∑ q ∈ Finset.range (Q+1), weight q) = 2 * I * tail Q ∧
    0 < 2 * I * tail Q :=
  omitted_mass_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero Q

theorem finite_list_strict (s : Finset ℕ) :
    2 * I * (∑ q ∈ s, weight q) < 2 * I * ∑' q, weight q :=
  finite_list_strict_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero s

theorem selection_limit {s : ℕ → Finset Index}
    (hs : ∀ᶠ N in atTop, s N ⊆ windows N) :
    Tendsto (fun N ↦ mass N (fun _ ↦ 1) (region N (s N)) - I * selectedWeight (s N))
      atTop (𝓝 0) :=
  selection_limit_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hs

theorem half_limit (q a : ℕ) (u : Bool)
    (ha : a < q) (hc : a.Coprime q) :
    Tendsto (fun N ↦ mass N (fun _ ↦ 1) (cell N ⟨q,a,u⟩)) atTop (𝓝 (I / (q : ℝ)^5)) :=
  half_limit_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero q a u ha hc

theorem moving_half
    {i : ℕ → Index} (hi : ∀ᶠ N in atTop, i N ∈ windows N) :
    Tendsto (fun N ↦ ((i N).1 : ℝ)^5 * mass N (fun _ ↦ 1) (cell N (i N)))
      atTop (𝓝 I) :=
  moving_half_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hi

theorem family_limit (d : Finset ℕ) :
    Tendsto (fun N ↦ mass N (fun _ ↦ 1) (region N (family d)))
      atTop (𝓝 (2 * I * ∑ q ∈ d, weight q)) :=
  family_limit_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero d

theorem missed_limit (d : Finset ℕ) :
    Tendsto (fun N ↦ mass N (fun _ ↦ 1) (Icc 0 1 \ region N (family d)))
      atTop (𝓝 (C₄ - 2 * I * ∑ q ∈ d, weight q)) :=
  missed_limit_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero d

theorem missed_cutoff (Q : ℕ) :
    Tendsto (fun N ↦ mass N (fun _ ↦ 1) (Icc 0 1 \ region N (family (Finset.range (Q+1)))))
      atTop (𝓝 (2 * I * tail Q)) :=
  missed_cutoff_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero Q

theorem spatial_ratio :
    Tendsto (fun N ↦ mass N spatialTest (Icc 0 1) / totalMass N) atTop
      (𝓝 (1 - 90 / Real.pi^4)) :=
  spatial_ratio_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

theorem weak_rate {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, ∀ g : ℝ → ℝ, UnitTest g →
      |mass N g (Icc 0 1) - I * ∑' q, pair g q| ≤ K * (N : ℝ)^(-p) :=
  paired_rate_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hp hp'

theorem circle_rate {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, ∀ g : ℝ → ℝ, UnitTest g → g 0 = g 1 →
      |mass N g (Icc 0 1) - 2*I * ∑' q, atom g q| ≤ K * (N : ℝ)^(-p) :=
  paired_circle_rate_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hp hp'

theorem total_rate {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, |totalMass N - C₄| ≤ K * (N : ℝ)^(-p) :=
  paired_total_rate_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hp hp'

theorem profile_and_tail {p : ℝ} (hp : 0 < p) (hp' : p < 1/3) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      |F t| + (∫ u in Ioi t, F u ^ 4) ≤ C * t^(-p) :=
  profile_and_tail_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hp hp'

theorem relative_rate {p : ℝ} (hp : 0 < p) (hp' : p < 1/3) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ i ∈ windows N,
      |(i.1 : ℝ)^5 * mass N (fun _ ↦ 1) (cell N i) - I| ≤ C * H N ^ (-p) :=
  relative_rate_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hp hp'

theorem variation {p : ℝ} (hp : 0 < p) (hp' : p < 1/3) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, ∀ S : ℝ, Wide N S →
      variationError N S + (C₄ - spreadMass N S) ≤ C * (N : ℝ)^(-p) :=
  variation_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hp hp'

theorem measurable_rate {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, ∀ S : ℝ, Wide N S → ∀ g : ℝ → ℝ, Measurable g →
      (∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ 1) →
      |mass N g (Icc 0 1) - (N : ℝ) * ∫ x in Icc (0 : ℝ) 1, g x * spread N S x| ≤
        C * (N : ℝ)^(-p) :=
  measurable_rate_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hp hp'

theorem integral_tail {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      (∫ u in Ioi t, F u ^ 4) ≤ C * t^(-(2*p)) :=
  integral_tail_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hp hp'

theorem refined_relative {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ i ∈ windows N,
      |(i.1 : ℝ)^5 * mass N (fun _ ↦ 1) (cell N i) - I| ≤ C * H N ^ (-(2*p)) :=
  refined_relative_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hp hp'

theorem prefix_estimate {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {N : ℕ}, 4 ≤ N → ∀ {a : ℕ → ℝ} {B : ℝ}, Prefix.Bound a N B →
      |Prefix.testSum a N| ≤ K * Real.sqrt B * (N:ℝ)^(1/2+ε) :=
  Prefix.estimate_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero he

theorem rational_center {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N a q : ℕ}, 4 ≤ N → 0 < q → a.Coprime q → a ≤ q →
      |U N ((a:ℝ)/q)| ≤ C * Real.sqrt q * (N:ℝ)^(-(1/2)+ε) :=
  Prefix.center_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero he

theorem root_profile {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → |F t| ≤ C*t^(-p) :=
  root_profile_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hp hp'

theorem root_variation {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, ∀ S : ℝ, Wide N S →
      variationError N S + (C₄ - spreadMass N S) ≤ C * (N : ℝ)^(-p) :=
  root_variation_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hp hp'

end FareyFourthMoment.Canonical
