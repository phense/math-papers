module

public import CramerPrimeGaps.ShortIntervals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.ExplicitPrimeBounds.ChebyshevDiff
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Mean-Square Short-Interval Primes, Selberg's Prime-Gap Variance, and Cramér's 1921 Bound under RH

This module formalizes Selberg's (1943) mean-square and almost-all short-interval prime theory and
Cramér's (1921) second-moment prime-gap bound under `RiemannHypothesis`, strictly under standard
Lean axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Continuous Fejér-kernel quadratic form (`fejer_integral_bound`)**:
   explicit $L^2$ upper bound for arbitrary trigonometric polynomials on $[A, B]$ via exact
   Fundamental Theorem of Calculus evaluation of the triangular kernel $K_R(t) = (1 - |t|/R)_+$.
2. **Unit-strip zero-density bound (`exists_unit_strip_zero_sum_le`)**:
   unconditional bound $\sum_{|\gamma| \le T} m_\rho / (1 + (t_0 - \gamma)^2) \ll \log(|t_0| + 2)$
   from Backlund–Jensen unit-interval counts and finite telescoping sums.
3. **Selberg's $L^2$ Hann-difference bound (`exists_hann_diff_l2_bound_of_rh`)**:
   mean-square estimate over $[X, 2X]$ proved via Fatou's lemma (`lintegral_liminf_le`),
   `fejer_integral_bound`, a two-band cutoff at $Y = \max(10, 1/\eta)$, and exponential
   change of variables (`lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn`).
4. **Exceptional-set measure and almost-all primes (`exists_primeFree_measure_bound_of_rh`,
   `exists_almost_all_shortInterval_prime_of_rh`)**:
   Markov's inequality (`meas_ge_le_lintegral_div`) yields
   $\mu(\{x \in [X, 2X] : \text{no prime in } (x, x + \delta x]\}) \ll (\log(4/\delta))^2 / \delta$
   and $\text{almost all}$ intervals $(x, x + \varphi(X) (\log X)^2]$ contain primes whenever
   $\varphi(X) \to \infty$.
5. **Prime-gap second moments (`exists_sum_primeGap_sq_le_of_rh`,
   `exists_sum_primeGap_sq_div_prime_le_of_rh`)**:
   Selberg's $\sum_{p_n \le X} (p_{n+1} - p_n)^2 \ll X (\log X)^3$ and Cramér's (1921)
   $\sum_{p_n \le X} (p_{n+1} - p_n)^2 / p_n \ll (\log X)^4$ via dyadic interval packing.
-/

open Complex Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate ENNReal

namespace MathPapers.CramerPrimeGaps

public section

/-! ### 1. Fejér Kernel Integral Bound for Trigonometric Polynomials -/

private noncomputable def fejerTriangle (R t : ℝ) : ℝ := max 0 (1 - |t| / R)

private lemma fejerTriangle_nonneg (R t : ℝ) : 0 ≤ fejerTriangle R t := le_max_left _ _

private lemma fejerTriangle_neg (R t : ℝ) : fejerTriangle R (-t) = fejerTriangle R t := by
  simp only [fejerTriangle, abs_neg]

private lemma fejerTriangle_continuous (R : ℝ) : Continuous (fejerTriangle R) := by
  unfold fejerTriangle
  fun_prop

private lemma fejerTriangle_eq_on_nonneg {R t : ℝ} (hR : 0 < R) (ht0 : 0 ≤ t) (htR : t ≤ R) :
    fejerTriangle R t = 1 - t / R := by
  unfold fejerTriangle
  rw [abs_of_nonneg ht0]
  exact max_eq_right (sub_nonneg.mpr ((div_le_one hR).mpr htR))

private lemma fejerTriangle_ge_half {R t : ℝ} (hR : 0 < R) (ht : t ∈ Set.Icc (-R / 2) (R / 2)) :
    1 ≤ 2 * fejerTriangle R t := by
  have habs : |t| ≤ R / 2 := abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have hdiv : |t| / R ≤ 1 / 2 := by rw [div_le_iff₀ hR]; linarith only [habs]
  have hmax : 1 / 2 ≤ fejerTriangle R t :=
    (by linarith only [hdiv] : 1 / 2 ≤ 1 - |t| / R).trans (le_max_right _ _)
  linarith only [hmax]

private lemma intervalIntegral_fejerTriangle_pos {R : ℝ} (hR : 0 < R) :
    ∫ t in (0 : ℝ)..R, fejerTriangle R t = R / 2 := by
  have hcongr : ∫ t in (0 : ℝ)..R, fejerTriangle R t = ∫ t in (0 : ℝ)..R, (1 - t / R) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hR.le] at ht
    exact fejerTriangle_eq_on_nonneg hR ht.1 ht.2
  rw [hcongr]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / (2 * R)) (1 - t / R) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * R)) (2 * t / (2 * R)) t := by
      convert (hasDerivAt_pow 2 t).div_const (2 * R) using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    convert h1.sub h2 using 1
    field_simp [hR.ne']
  have hint : IntervalIntegrable (fun s : ℝ ↦ 1 - s / R) volume 0 R :=
    (by fun_prop : Continuous (fun s : ℝ ↦ 1 - s / R)).intervalIntegrable 0 R
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  field_simp [hR.ne']
  ring

private lemma intervalIntegral_fejerTriangle_cos_pos {R ω : ℝ} (hR : 0 < R) (hω : ω ≠ 0) :
    ∫ t in (0 : ℝ)..R, fejerTriangle R t * Real.cos (ω * t) =
      (1 - Real.cos (ω * R)) / (R * ω ^ 2) := by
  have hcongr : ∫ t in (0 : ℝ)..R, fejerTriangle R t * Real.cos (ω * t) =
      ∫ t in (0 : ℝ)..R, (1 - t / R) * Real.cos (ω * t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hR.le] at ht
    rw [fejerTriangle_eq_on_nonneg hR ht.1 ht.2]
  rw [hcongr]
  set F : ℝ → ℝ := fun t ↦
    (1 - t / R) * (Real.sin (ω * t) / ω) - Real.cos (ω * t) / (R * ω ^ 2)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt F ((1 - t / R) * Real.cos (ω * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s / R) (-1 / R) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const R) using 1
      · ext s; simp [div_eq_mul_inv]
      · ring
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      convert (hasDerivAt_id t).const_mul ω using 1
      · ext s; simp
      · ring
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s) / ω)
        (Real.cos (ω * t) * ω / ω) t :=
      ((Real.hasDerivAt_sin (ω * t)).comp t hlin).div_const ω
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s) / (R * ω ^ 2))
        ((-Real.sin (ω * t) * ω) / (R * ω ^ 2)) t :=
      ((Real.hasDerivAt_cos (ω * t)).comp t hlin).div_const (R * ω ^ 2)
    convert (h1.mul h2).sub h3 using 1
    field_simp [hR.ne', hω]
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ (1 - s / R) * Real.cos (ω * s)) volume 0 R :=
    (by fun_prop : Continuous (fun s : ℝ ↦ (1 - s / R) * Real.cos (ω * s))).intervalIntegrable 0 R
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, zero_div, sub_zero, mul_zero, Real.sin_zero, zero_mul, Real.cos_zero,
    div_self hR.ne', sub_self]
  ring

private noncomputable def fejerCosHat (R ω : ℝ) : ℝ :=
  ∫ t in (-R)..R, fejerTriangle R t * Real.cos (ω * t)

private lemma intervalIntegral_fejerTriangle_sin_eq_zero (R ω : ℝ) :
    ∫ t in (-R)..R, fejerTriangle R t * Real.sin (ω * t) = 0 := by
  set f : ℝ → ℝ := fun t ↦ fejerTriangle R t * Real.sin (ω * t)
  have hf_cont : Continuous f := by dsimp only [f]; exact (fejerTriangle_continuous R).mul (by fun_prop)
  have h1 : IntervalIntegrable f volume (-R) 0 := hf_cont.intervalIntegrable _ _
  have h2 : IntervalIntegrable f volume 0 R := hf_cont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hflip : ∫ t in (-R)..0, f t = -∫ t in (0 : ℝ)..R, f t := by
    have hcomp := intervalIntegral.integral_comp_neg f (a := 0) (b := R)
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    have hodd : ∫ t in (0 : ℝ)..R, f (-t) = ∫ t in (0 : ℝ)..R, -f t := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [f]
      rw [fejerTriangle_neg, mul_neg, Real.sin_neg]
      ring
    rw [hodd, intervalIntegral.integral_neg]
  linarith only [hflip]

private lemma fejerCosHat_eq_two_mul {R ω : ℝ} :
    fejerCosHat R ω = 2 * ∫ t in (0 : ℝ)..R, fejerTriangle R t * Real.cos (ω * t) := by
  set f : ℝ → ℝ := fun t ↦ fejerTriangle R t * Real.cos (ω * t)
  have hf_cont : Continuous f := by dsimp only [f]; exact (fejerTriangle_continuous R).mul (by fun_prop)
  have h1 : IntervalIntegrable f volume (-R) 0 := hf_cont.intervalIntegrable _ _
  have h2 : IntervalIntegrable f volume 0 R := hf_cont.intervalIntegrable _ _
  unfold fejerCosHat
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have heven : ∫ t in (-R)..0, f t = ∫ t in (0 : ℝ)..R, f t := by
    have hcomp := intervalIntegral.integral_comp_neg f (a := 0) (b := R)
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [f]
    rw [fejerTriangle_neg, mul_neg, Real.cos_neg]
  linarith only [heven]

private lemma fejerCosHat_nonneg {R : ℝ} (hR : 0 < R) (ω : ℝ) : 0 ≤ fejerCosHat R ω := by
  rw [fejerCosHat_eq_two_mul]
  by_cases hω : ω = 0
  · subst hω
    simp only [zero_mul, Real.cos_zero, mul_one, intervalIntegral_fejerTriangle_pos hR]
    linarith only [hR]
  · rw [intervalIntegral_fejerTriangle_cos_pos hR hω]
    have hcos : 0 ≤ 1 - Real.cos (ω * R) := sub_nonneg.mpr (Real.cos_le_one _)
    positivity

private lemma fejerCosHat_le_five_mul {R : ℝ} (hR : 0 < R) (ω : ℝ) :
    fejerCosHat R ω ≤ 5 * R / (1 + (R * ω) ^ 2) := by
  have hR_le : fejerCosHat R ω ≤ R := by
    rw [fejerCosHat_eq_two_mul]
    have hmono : ∫ t in (0 : ℝ)..R, fejerTriangle R t * Real.cos (ω * t) ≤
        ∫ t in (0 : ℝ)..R, fejerTriangle R t := by
      refine intervalIntegral.integral_mono_on hR.le ?_ ?_ fun t _ ↦ ?_
      · exact ((fejerTriangle_continuous R).mul (by fun_prop)).intervalIntegrable _ _
      · exact (fejerTriangle_continuous R).intervalIntegrable _ _
      · exact mul_le_of_le_one_right (fejerTriangle_nonneg R t) (Real.cos_le_one _)
    rw [intervalIntegral_fejerTriangle_pos hR] at hmono
    linarith only [hmono]
  have hden_pos : 0 < 1 + (R * ω) ^ 2 := by positivity
  rw [le_div_iff₀ hden_pos]
  by_cases hω : ω = 0
  · subst hω; simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, mul_one]
    linarith only [hR_le, hR]
  · have hmul : fejerCosHat R ω * (R * ω) ^ 2 ≤ 4 * R := by
      rw [fejerCosHat_eq_two_mul, intervalIntegral_fejerTriangle_cos_pos hR hω]
      have heq : 2 * ((1 - Real.cos (ω * R)) / (R * ω ^ 2)) * (R * ω) ^ 2 =
          2 * (1 - Real.cos (ω * R)) * R := by
        field_simp [hR.ne', hω]
      rw [heq]
      have hcos : 1 - Real.cos (ω * R) ≤ 2 := by linarith only [Real.neg_one_le_cos (ω * R)]
      nlinarith only [hcos, hR]
    linarith only [hR_le, hmul,
      show fejerCosHat R ω * (1 + (R * ω) ^ 2) = fejerCosHat R ω + fejerCosHat R ω * (R * ω) ^ 2 by ring]

private lemma norm_sq_eq_mul_conj_re (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma re_mul_cexp_I_mul (c : ℂ) (ω t : ℝ) :
    (c * Complex.exp (I * (ω : ℂ) * (t : ℂ))).re =
      c.re * Real.cos (ω * t) - c.im * Real.sin (ω * t) := by
  have harg : I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, zero_add, add_zero]

private lemma integral_fejer_re_mul_cexp (R : ℝ) (c : ℂ) (ω : ℝ) :
    ∫ t in (-R)..R, 2 * fejerTriangle R t * (c * Complex.exp (I * (ω : ℂ) * (t : ℂ))).re =
      2 * c.re * fejerCosHat R ω := by
  have hrew : (fun t : ℝ ↦ 2 * fejerTriangle R t * (c * Complex.exp (I * (ω : ℂ) * (t : ℂ))).re) =
      fun t : ℝ ↦
        (2 * c.re) * (fejerTriangle R t * Real.cos (ω * t)) -
          (2 * c.im) * (fejerTriangle R t * Real.sin (ω * t)) := by
    ext t
    rw [re_mul_cexp_I_mul]
    ring
  rw [hrew]
  have hint_c : IntervalIntegrable (fun t : ℝ ↦ (2 * c.re) * (fejerTriangle R t * Real.cos (ω * t)))
      volume (-R) R :=
    (continuous_const.mul ((fejerTriangle_continuous R).mul (by fun_prop))).intervalIntegrable _ _
  have hint_s : IntervalIntegrable (fun t : ℝ ↦ (2 * c.im) * (fejerTriangle R t * Real.sin (ω * t)))
      volume (-R) R :=
    (continuous_const.mul ((fejerTriangle_continuous R).mul (by fun_prop))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hint_c hint_s, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral_fejerTriangle_sin_eq_zero, mul_zero, sub_zero]
  rfl

/-- **Fejér-kernel $L^2$ upper bound for arbitrary trigonometric polynomials on $[A, B]$**. -/
theorem fejer_integral_bound {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (a : ι → ℂ) (γ : ι → ℝ) {A B : ℝ} (hAB : A < B) :
    ∫ u in A..B, ‖∑ i ∈ s, (w i : ℂ) * a i * Complex.exp (I * (γ i : ℂ) * (u : ℂ))‖ ^ 2 ≤
      10 * (B - A) * ∑ i ∈ s, w i * ‖a i‖ ^ 2 *
        ∑ j ∈ s, w j / (1 + ((B - A) * (γ i - γ j)) ^ 2) := by
  set R : ℝ := B - A
  have hR : 0 < R := sub_pos.mpr hAB
  set m : ℝ := (A + B) / 2
  set b : ι → ℂ := fun i ↦ a i * Complex.exp (I * (γ i : ℂ) * (m : ℂ))
  have hb_norm : ∀ i : ι, ‖b i‖ = ‖a i‖ := fun i ↦ by
    dsimp only [b]
    rw [norm_mul, show I * (γ i : ℂ) * (m : ℂ) = ((γ i * m : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  set S : ℝ → ℂ := fun t ↦ ∑ i ∈ s, (w i : ℂ) * b i * Complex.exp (I * (γ i : ℂ) * (t : ℂ))
  have hS_cont : Continuous S := by
    dsimp only [S]
    fun_prop
  have hshift : ∫ u in A..B, ‖∑ i ∈ s, (w i : ℂ) * a i * Complex.exp (I * (γ i : ℂ) * (u : ℂ))‖ ^ 2 =
      ∫ t in (-R / 2)..(R / 2), ‖S t‖ ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun u : ℝ ↦ ‖∑ i ∈ s, (w i : ℂ) * a i * Complex.exp (I * (γ i : ℂ) * (u : ℂ))‖ ^ 2)
      m (a := -R / 2) (b := R / 2)
    have hA_eq : m + -R / 2 = A := by dsimp only [m, R]; ring
    have hB_eq : m + R / 2 = B := by dsimp only [m, R]; ring
    rw [hA_eq, hB_eq] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [b]
    rw [show I * (γ i : ℂ) * ((m + t : ℝ) : ℂ) =
        I * (γ i : ℂ) * (m : ℂ) + I * (γ i : ℂ) * (t : ℂ) by push_cast; ring,
      Complex.exp_add]
    ring
  have htri_le : ∫ t in (-R / 2)..(R / 2), ‖S t‖ ^ 2 ≤
      ∫ t in (-R)..R, 2 * fejerTriangle R t * ‖S t‖ ^ 2 := by
    have hcont_g : Continuous (fun t : ℝ ↦ 2 * fejerTriangle R t * ‖S t‖ ^ 2) :=
      (continuous_const.mul (fejerTriangle_continuous R)).mul (hS_cont.norm.pow 2)
    have h1 : ∫ t in (-R / 2)..(R / 2), ‖S t‖ ^ 2 ≤
        ∫ t in (-R / 2)..(R / 2), 2 * fejerTriangle R t * ‖S t‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on (by linarith only [hR])
        ((hS_cont.norm.pow 2).intervalIntegrable _ _) (hcont_g.intervalIntegrable _ _) fun t ht ↦ ?_
      have hhalf := fejerTriangle_ge_half hR ht
      exact le_mul_of_one_le_left (sq_nonneg _) hhalf
    have hleft_nn : 0 ≤ ∫ t in (-R)..(-R / 2), 2 * fejerTriangle R t * ‖S t‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith only [hR]) fun t _ ↦
        mul_nonneg (mul_nonneg (by norm_num) (fejerTriangle_nonneg R t)) (sq_nonneg _)
    have hright_nn : 0 ≤ ∫ t in (R / 2)..R, 2 * fejerTriangle R t * ‖S t‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith only [hR]) fun t _ ↦
        mul_nonneg (mul_nonneg (by norm_num) (fejerTriangle_nonneg R t)) (sq_nonneg _)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont_g.intervalIntegrable (-R) (-R / 2) (μ := volume))
      (hcont_g.intervalIntegrable (-R / 2) (R / 2) (μ := volume))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_g.intervalIntegrable (-R) (R / 2) (μ := volume))
      (hcont_g.intervalIntegrable (R / 2) R (μ := volume))
    linarith only [h1, hleft_nn, hright_nn, hsplit, hsplit2]
  set c : ι → ι → ℂ := fun i j ↦ ((w i * w j : ℝ) : ℂ) * (b i * conj (b j))
  have hexpand : ∀ t : ℝ, ‖S t‖ ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, (c i j * Complex.exp (I * ((γ i - γ j : ℝ) : ℂ) * (t : ℂ))).re := by
    intro t
    rw [norm_sq_eq_mul_conj_re]
    dsimp only [S]
    rw [map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    calc ((w i : ℂ) * b i * Complex.exp (I * (γ i : ℂ) * (t : ℂ))) *
          ((w j : ℂ) * conj (b j) * Complex.exp (-I * (γ j : ℂ) * (t : ℂ)))
        = (((w i * w j : ℝ) : ℂ) * (b i * conj (b j))) *
            (Complex.exp (I * (γ i : ℂ) * (t : ℂ)) * Complex.exp (-I * (γ j : ℂ) * (t : ℂ))) := by
          push_cast; ring
      _ = c i j * Complex.exp (I * ((γ i - γ j : ℝ) : ℂ) * (t : ℂ)) := by
          rw [← Complex.exp_add]
          dsimp only [c]
          congr 2
          push_cast; ring
  have hint_expand :
      ∫ t in (-R)..R, 2 * fejerTriangle R t * ‖S t‖ ^ 2 =
        ∑ i ∈ s, ∑ j ∈ s, 2 * (c i j).re * fejerCosHat R (γ i - γ j) := by
    have hrew : (fun t : ℝ ↦ 2 * fejerTriangle R t * ‖S t‖ ^ 2) =
        fun t : ℝ ↦ ∑ i ∈ s, ∑ j ∈ s,
          2 * fejerTriangle R t * (c i j * Complex.exp (I * ((γ i - γ j : ℝ) : ℂ) * (t : ℂ))).re := by
      ext t
      rw [hexpand t, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    rw [hrew, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ ↦ integral_fejer_re_mul_cexp R (c i j) (γ i - γ j)
      · intro j _
        exact ((continuous_const.mul (fejerTriangle_continuous R)).mul (by fun_prop)).intervalIntegrable _ _
    · intro i _
      have hcont_i : Continuous (fun t : ℝ ↦ ∑ j ∈ s,
          2 * fejerTriangle R t * (c i j * Complex.exp (I * ((γ i - γ j : ℝ) : ℂ) * (t : ℂ))).re) := by
        unfold fejerTriangle; fun_prop
      exact hcont_i.intervalIntegrable _ _
  have hterm_le : ∀ i ∈ s, ∀ j ∈ s,
      2 * (c i j).re * fejerCosHat R (γ i - γ j) ≤
        5 * R * (w i * w j * (‖a i‖ ^ 2 + ‖a j‖ ^ 2)) / (1 + (R * (γ i - γ j)) ^ 2) := by
    intro i hi j hj
    have hwi := hw i hi
    have hwj := hw j hj
    have hre_le : (c i j).re ≤ w i * w j * ((‖a i‖ ^ 2 + ‖a j‖ ^ 2) / 2) := by
      have h1 : (c i j).re ≤ ‖c i j‖ := Complex.re_le_norm (c i j)
      have hnorm : ‖c i j‖ = w i * w j * (‖a i‖ * ‖a j‖) := by
        dsimp only [c]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hwi hwj),
          norm_mul, Complex.norm_conj, hb_norm, hb_norm]
      have ham : ‖a i‖ * ‖a j‖ ≤ (‖a i‖ ^ 2 + ‖a j‖ ^ 2) / 2 := by
        linarith only [sq_nonneg (‖a i‖ - ‖a j‖)]
      calc (c i j).re ≤ ‖c i j‖ := h1
        _ = w i * w j * (‖a i‖ * ‖a j‖) := hnorm
        _ ≤ w i * w j * ((‖a i‖ ^ 2 + ‖a j‖ ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left ham (mul_nonneg hwi hwj)
    have hhat_nn := fejerCosHat_nonneg hR (γ i - γ j)
    have hhat_ub := fejerCosHat_le_five_mul hR (γ i - γ j)
    have h1 : 2 * (c i j).re * fejerCosHat R (γ i - γ j) ≤
        (w i * w j * (‖a i‖ ^ 2 + ‖a j‖ ^ 2)) * fejerCosHat R (γ i - γ j) := by
      have h2 := mul_le_mul_of_nonneg_right hre_le hhat_nn
      linarith only [h2,
        show 2 * (w i * w j * ((‖a i‖ ^ 2 + ‖a j‖ ^ 2) / 2)) * fejerCosHat R (γ i - γ j) =
          (w i * w j * (‖a i‖ ^ 2 + ‖a j‖ ^ 2)) * fejerCosHat R (γ i - γ j) by ring]
    have h2 : (w i * w j * (‖a i‖ ^ 2 + ‖a j‖ ^ 2)) * fejerCosHat R (γ i - γ j) ≤
        (w i * w j * (‖a i‖ ^ 2 + ‖a j‖ ^ 2)) * (5 * R / (1 + (R * (γ i - γ j)) ^ 2)) :=
      mul_le_mul_of_nonneg_left hhat_ub (by positivity)
    linarith only [h1, h2,
      show (w i * w j * (‖a i‖ ^ 2 + ‖a j‖ ^ 2)) * (5 * R / (1 + (R * (γ i - γ j)) ^ 2)) =
        5 * R * (w i * w j * (‖a i‖ ^ 2 + ‖a j‖ ^ 2)) / (1 + (R * (γ i - γ j)) ^ 2) by ring]
  have hsum_le :
      ∑ i ∈ s, ∑ j ∈ s, 2 * (c i j).re * fejerCosHat R (γ i - γ j) ≤
        ∑ i ∈ s, ∑ j ∈ s, 5 * R * (w i * w j * (‖a i‖ ^ 2 + ‖a j‖ ^ 2)) / (1 + (R * (γ i - γ j)) ^ 2) :=
    Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm_le i hi j hj
  have hsplit_sum :
      (∑ i ∈ s, ∑ j ∈ s, 5 * R * (w i * w j * (‖a i‖ ^ 2 + ‖a j‖ ^ 2)) / (1 + (R * (γ i - γ j)) ^ 2)) =
        10 * R * ∑ i ∈ s, w i * ‖a i‖ ^ 2 * ∑ j ∈ s, w j / (1 + (R * (γ i - γ j)) ^ 2) := by
    have h1 : ∀ i j,
        5 * R * (w i * w j * (‖a i‖ ^ 2 + ‖a j‖ ^ 2)) / (1 + (R * (γ i - γ j)) ^ 2) =
          5 * R * (w i * ‖a i‖ ^ 2 * (w j / (1 + (R * (γ i - γ j)) ^ 2))) +
          5 * R * (w j * ‖a j‖ ^ 2 * (w i / (1 + (R * (γ j - γ i)) ^ 2))) := by
      intro i j
      have hsq : (R * (γ j - γ i)) ^ 2 = (R * (γ i - γ j)) ^ 2 := by ring
      rw [hsq]
      ring
    simp_rw [h1, Finset.sum_add_distrib]
    have hswap :
        (∑ i ∈ s, ∑ j ∈ s, 5 * R * (w j * ‖a j‖ ^ 2 * (w i / (1 + (R * (γ j - γ i)) ^ 2)))) =
          ∑ i ∈ s, ∑ j ∈ s, 5 * R * (w i * ‖a i‖ ^ 2 * (w j / (1 + (R * (γ i - γ j)) ^ 2))) := by
      rw [Finset.sum_comm]
    rw [hswap]
    have hcomb :
        (∑ i ∈ s, ∑ j ∈ s, 5 * R * (w i * ‖a i‖ ^ 2 * (w j / (1 + (R * (γ i - γ j)) ^ 2)))) =
          5 * R * ∑ i ∈ s, w i * ‖a i‖ ^ 2 * ∑ j ∈ s, w j / (1 + (R * (γ i - γ j)) ^ 2) := by
      simp_rw [← Finset.mul_sum]
    rw [hcomb]
    ring
  calc ∫ u in A..B, ‖∑ i ∈ s, (w i : ℂ) * a i * Complex.exp (I * (γ i : ℂ) * (u : ℂ))‖ ^ 2
      = ∫ t in (-R / 2)..(R / 2), ‖S t‖ ^ 2 := hshift
    _ ≤ ∫ t in (-R)..R, 2 * fejerTriangle R t * ‖S t‖ ^ 2 := htri_le
    _ = ∑ i ∈ s, ∑ j ∈ s, 2 * (c i j).re * fejerCosHat R (γ i - γ j) := hint_expand
    _ ≤ ∑ i ∈ s, ∑ j ∈ s,
          5 * R * (w i * w j * (‖a i‖ ^ 2 + ‖a j‖ ^ 2)) / (1 + (R * (γ i - γ j)) ^ 2) := hsum_le
    _ = 10 * R * ∑ i ∈ s, w i * ‖a i‖ ^ 2 * ∑ j ∈ s, w j / (1 + (R * (γ i - γ j)) ^ 2) := hsplit_sum

/-! ### 2. Unconditional Unit-Strip Zero-Density Sum Bound -/

private lemma sum_order_Ioc_le_zetaZeroCount_sub {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B)
    (s : Finset ℂ) :
    (∑ ρ ∈ s, if A < ρ.im ∧ ρ.im ≤ B then
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) else 0) ≤
      (ExplicitPrimeAbundancy.zetaZeroCount B : ℝ) -
        (ExplicitPrimeAbundancy.zetaZeroCount A : ℝ) := by
  set ξ := TauCeti.LFunctions.zetaEntireCompletion
  have hfinA := ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip A
  have hfinB := ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip B
  set U : Finset ℂ := s ∪ hfinA.toFinset ∪ hfinB.toFinset
  have hsupp : ∀ {X : ℝ} (hfinX : {ρ : ℂ | ξ ρ = 0 ∧ |ρ.im| ≤ X}.Finite),
      (hfinX.toFinset : Set ℂ) ⊆ (U : Set ℂ) →
      (ExplicitPrimeAbundancy.zetaZeroCount X : ℝ) =
        ∑ ρ ∈ U, if 0 < ρ.im ∧ ρ.im ≤ X then (analyticOrderNatAt ξ ρ : ℝ) else 0 := by
    intro X hfinX hsub
    rw [ExplicitPrimeAbundancy.zetaZeroCount_eq]
    rw [finsum_eq_sum_of_support_subset _ (s := U)]
    · rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      dsimp only [ξ]
      split_ifs <;> simp
    · intro ρ hρ
      rw [Function.mem_support] at hρ
      have hcond : 0 < ρ.im ∧ ρ.im ≤ X := by
        by_contra h
        exact hρ (by simp [h])
      have hord_ne : analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ ≠ 0 := by
        intro h0; apply hρ; simp [hcond, h0]
      have hξ0 : TauCeti.LFunctions.zetaEntireCompletion ρ = 0 :=
        apply_eq_zero_of_analyticOrderNatAt_ne_zero hord_ne
      exact hsub (Finset.mem_coe.mpr (hfinX.mem_toFinset.mpr ⟨hξ0, by rw [abs_of_pos hcond.1]; exact hcond.2⟩))
  have hsubA : (hfinA.toFinset : Set ℂ) ⊆ (U : Set ℂ) := fun _ hx ↦
    Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have hsubB : (hfinB.toFinset : Set ℂ) ⊆ (U : Set ℂ) := fun _ hx ↦
    Finset.mem_coe.mpr (Finset.mem_union_right _ hx)
  rw [hsupp hfinB hsubB, hsupp hfinA hsubA, ← Finset.sum_sub_distrib]
  have hsU : s ⊆ U := fun _ hx ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsU fun ρ _ _ ↦ ?_).trans
    (Finset.sum_le_sum fun ρ _ ↦ ?_)
  · split_ifs <;> positivity
  · split_ifs with hI hB hA'
    · exfalso; exact not_le_of_gt hI.1 hA'.2
    · rw [sub_zero]
    · exfalso; exact hB ⟨lt_of_le_of_lt hA hI.1, hI.2⟩
    · exfalso; exact hB ⟨lt_of_le_of_lt hA hI.1, hI.2⟩
    · rw [sub_self]
    · rw [sub_zero]; exact Nat.cast_nonneg _
    · exfalso; exact ‹¬ (0 < ρ.im ∧ ρ.im ≤ B)› ⟨‹0 < ρ.im ∧ ρ.im ≤ A›.1, ‹0 < ρ.im ∧ ρ.im ≤ A›.2.trans hAB⟩
    · norm_num

private lemma zetaZeroCount_eleven_le :
    (ExplicitPrimeAbundancy.zetaZeroCount 11 : ℝ) ≤ 36 := by
  have h10 : (10 : ℝ) ≤ 11 := by norm_num
  have hN := (abs_le.mp (ExplicitPrimeAbundancy.abs_zetaZeroCount_sub_main_le h10)).2
  have hlog_pi : Real.log (11 / (2 * π)) < 1 := by
    have hlt : 11 / (2 * π) < Real.exp 1 := by
      have hpi := Real.pi_gt_three
      have he := Real.exp_one_gt_d9
      have h1 : 11 / (2 * π) < 2 := by rw [div_lt_iff₀ (by positivity)]; linarith only [hpi]
      linarith only [h1, he]
    exact (Real.log_lt_iff_lt_exp (by positivity)).mpr hlt
  have hlog11 : Real.log 11 < 5 / 2 := by
    have hpow : (11 : ℝ) < Real.exp (5 / 2 : ℝ) := by
      have he5 : (11 : ℝ) < (271 / 100 : ℝ) ^ 2 * (16 / 10) := by norm_num
      have hexp1 : (271 / 100 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have hexp_half : (16 / 10 : ℝ) < Real.exp (1 / 2 : ℝ) := by
        have h1 : (16 / 10 : ℝ) ^ 2 < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have h2 : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by
          rw [sq, ← Real.exp_add]; norm_num
        nlinarith only [h1, h2, Real.exp_pos (1 / 2 : ℝ)]
      have h25 : Real.exp (5 / 2 : ℝ) = (Real.exp 1) ^ 2 * Real.exp (1 / 2 : ℝ) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
      have hmul : (271 / 100 : ℝ) ^ 2 * (16 / 10) < (Real.exp 1) ^ 2 * Real.exp (1 / 2 : ℝ) := by
        have hsq : (271 / 100 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
          pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
        nlinarith only [hsq, hexp_half, Real.exp_pos (1 / 2 : ℝ)]
      linarith only [he5, hmul, h25]
    exact (Real.log_lt_iff_lt_exp (by positivity)).mpr hpow
  have h11pi : 11 / (2 * π) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [Real.pi_gt_three]
  have h11pi_nn : 1 ≤ 11 / (2 * π) := by
    rw [one_le_div (by positivity)]; linarith only [Real.pi_lt_d4]
  have hlog_pi_nn : 0 ≤ Real.log (11 / (2 * π)) := Real.log_nonneg h11pi_nn
  have hprod : (11 / (2 * π)) * Real.log (11 / (2 * π)) ≤ 2 * 1 :=
    mul_le_mul h11pi hlog_pi.le hlog_pi_nn (by norm_num)
  have hpos_div : 11 / (2 * π) ≥ 3 / 2 := by
    rw [ge_iff_le, le_div_iff₀ (by positivity)]; linarith only [Real.pi_lt_d4]
  linarith only [hN, hprod, hpos_div, hlog11]

private lemma zetaZeroCount_diff_unit_le {u₁ u₂ : ℝ} (hu₁ : 10 ≤ u₁) (hu₁₂ : u₁ < u₂)
    (hgap : u₂ - u₁ ≤ 2) :
    (ExplicitPrimeAbundancy.zetaZeroCount u₂ : ℝ) -
        (ExplicitPrimeAbundancy.zetaZeroCount u₁ : ℝ) ≤
      10 * Real.log u₂ + 42 := by
  have hu₂ : 10 ≤ u₂ := by linarith only [hu₁, hu₁₂]
  have hN₁ := (abs_le.mp (ExplicitPrimeAbundancy.abs_zetaZeroCount_sub_main_le hu₁)).1
  have hN₂ := (abs_le.mp (ExplicitPrimeAbundancy.abs_zetaZeroCount_sub_main_le hu₂)).2
  set F : ℝ → ℝ := fun u ↦ (u / (2 * π)) * Real.log (u / (2 * π)) - u / (2 * π)
  have hderiv : ∀ u ∈ Set.Ioo u₁ u₂,
      HasDerivAt F ((1 / (2 * π)) * Real.log (u / (2 * π))) u := by
    intro u hu
    have hu_pos : 0 < u := by linarith only [hu₁, hu.1]
    have h1 := (hasDerivAt_id' u).div_const (2 * π)
    have h2 := h1.log (div_pos hu_pos (by positivity)).ne'
    convert (h1.mul h2).sub h1 using 1
    field_simp [hu_pos.ne', Real.pi_pos.ne']
    ring
  have hcont : ContinuousOn F (Set.Icc u₁ u₂) := by
    have hdiv : ContinuousOn (fun u : ℝ ↦ u / (2 * π)) (Set.Icc u₁ u₂) :=
      continuousOn_id.div_const (2 * π)
    have hlog : ContinuousOn (fun u : ℝ ↦ Real.log (u / (2 * π))) (Set.Icc u₁ u₂) :=
      hdiv.log fun u hu ↦ (div_pos (by linarith only [hu₁, hu.1]) (by positivity)).ne'
    exact (hdiv.mul hlog).sub hdiv
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F _ hu₁₂ hcont hderiv
  have hc_pos : 0 < c := by linarith only [hu₁, hc.1]
  have hc_2pi : c / (2 * π) ≤ u₂ := by
    calc c / (2 * π) ≤ c := div_le_self hc_pos.le (by linarith only [Real.pi_gt_three])
      _ ≤ u₂ := hc.2.le
  have hF_diff : F u₂ - F u₁ ≤ (1 / π) * Real.log u₂ := by
    have hdiv : (F u₂ - F u₁) / (u₂ - u₁) = (1 / (2 * π)) * Real.log (c / (2 * π)) := hslope.symm
    have hmul_eq : F u₂ - F u₁ = (u₂ - u₁) * ((1 / (2 * π)) * Real.log (c / (2 * π))) := by
      have hne : u₂ - u₁ ≠ 0 := (sub_pos.mpr hu₁₂).ne'
      rw [← hdiv, mul_div_cancel₀ _ hne]
    have hlogc_nn : 0 ≤ Real.log (c / (2 * π)) := by
      refine Real.log_nonneg ?_
      rw [one_le_div (by positivity)]
      linarith only [hu₁, hc.1, Real.pi_lt_d4]
    have hlogc_ub : Real.log (c / (2 * π)) ≤ Real.log u₂ :=
      Real.log_le_log (div_pos hc_pos (by positivity)) hc_2pi
    calc F u₂ - F u₁ = (u₂ - u₁) * ((1 / (2 * π)) * Real.log (c / (2 * π))) := hmul_eq
      _ ≤ 2 * ((1 / (2 * π)) * Real.log u₂) :=
          mul_le_mul hgap (mul_le_mul_of_nonneg_left hlogc_ub (by positivity))
            (by positivity) (by norm_num)
      _ = (1 / π) * Real.log u₂ := by ring
  have hpi_le1 : 1 / π ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith only [Real.pi_gt_three]
  have hlog1 : Real.log u₁ ≤ Real.log u₂ := Real.log_le_log (by linarith only [hu₁]) hu₁₂.le
  have hlog2_nn : 0 ≤ Real.log u₂ := Real.log_nonneg (by linarith only [hu₁, hu₁₂])
  have hF_ub : F u₂ - F u₁ ≤ Real.log u₂ := hF_diff.trans (mul_le_of_le_one_left hlog2_nn hpi_le1)
  dsimp only [F] at hF_ub
  linarith only [hN₁, hN₂, hF_ub, hlog1, hlog2_nn]

private lemma unit_interval_zero_count_le (n : ℤ) (s : Finset ℂ)
    (hs : ∀ ρ ∈ s, TauCeti.LFunctions.zetaEntireCompletion ρ = 0) :
    (∑ ρ ∈ s, if (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1 then
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) else 0) ≤
      200 * Real.log (|(n : ℝ)| + 3) := by
  set ξ := TauCeti.LFunctions.zetaEntireCompletion
  by_cases hn_abs : |n| ≤ 10
  · have hsum_36 : (∑ ρ ∈ s, if (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1 then
        (analyticOrderNatAt ξ ρ : ℝ) else 0) ≤ 36 := by
      by_cases hn0 : 0 ≤ n
      · have hle : (∑ ρ ∈ s, if (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1 then
            (analyticOrderNatAt ξ ρ : ℝ) else 0) ≤
            (∑ ρ ∈ s, if 0 < ρ.im ∧ ρ.im ≤ 11 then (analyticOrderNatAt ξ ρ : ℝ) else 0) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso
            have hne0 : ρ.im ≠ 0 := fun him ↦
              ExplicitPrimeAbundancy.zetaEntireCompletion_ne_zero_of_im_eq_zero_aux him (hs ρ hρ)
            have hn_ge0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
            have hn_le10 : (n : ℝ) ≤ 10 := by exact_mod_cast (abs_le.mp hn_abs).2
            exact h2 ⟨lt_of_le_of_ne (hn_ge0.trans h1.1) hne0.symm,
              h1.2.le.trans (by linarith only [hn_le10])⟩
          · exact Nat.cast_nonneg _
          · exact le_rfl
        have hdiff := sum_order_Ioc_le_zetaZeroCount_sub le_rfl (by norm_num : (0 : ℝ) ≤ 11) s
        have hN0 : ExplicitPrimeAbundancy.zetaZeroCount 0 = 0 := by
          rw [ExplicitPrimeAbundancy.zetaZeroCount_eq]
          simp [show ∀ x : ℝ, ¬(0 < x ∧ x ≤ 0) from fun x h ↦ not_lt.mpr h.2 h.1]
        rw [hN0, Nat.cast_zero, sub_zero] at hdiff
        exact hle.trans (hdiff.trans zetaZeroCount_eleven_le)
      · push Not at hn0
        have hn_le1 : n ≤ -1 := Int.le_sub_one_of_lt hn0
        set sConj := s.image star
        have hconj_eq :
            (∑ ρ ∈ s, if (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1 then
                (analyticOrderNatAt ξ ρ : ℝ) else 0) ≤
              ∑ ρ ∈ sConj, if 0 < ρ.im ∧ ρ.im ≤ 11 then (analyticOrderNatAt ξ ρ : ℝ) else 0 := by
          have hmap :
              (∑ ρ ∈ s, if (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1 then
                  (analyticOrderNatAt ξ ρ : ℝ) else 0) ≤
                ∑ ρ ∈ s, if 0 < (conj ρ).im ∧ (conj ρ).im ≤ 11 then
                    (analyticOrderNatAt ξ (conj ρ) : ℝ) else 0 := by
            refine Finset.sum_le_sum fun ρ _ ↦ ?_
            rw [ExplicitPrimeAbundancy.analyticOrderNatAt_zetaEntireCompletion_conj_aux ρ]
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso
              have hn_R1 : (n : ℝ) + 1 ≤ 0 := by exact_mod_cast (show n + 1 ≤ 0 by omega)
              have hn_ge10 : (-10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (abs_le.mp hn_abs).1
              have him_conj : (conj ρ).im = -ρ.im := by simp
              exact h2 ⟨by linarith only [him_conj, h1.2, hn_R1],
                by linarith only [him_conj, h1.1, hn_ge10]⟩
            · exact Nat.cast_nonneg _
            · exact le_rfl
          have hsum_img :
              (∑ ρ ∈ sConj, if 0 < ρ.im ∧ ρ.im ≤ 11 then (analyticOrderNatAt ξ ρ : ℝ) else 0) =
                ∑ ρ ∈ s, if 0 < (conj ρ).im ∧ (conj ρ).im ≤ 11 then
                    (analyticOrderNatAt ξ (conj ρ) : ℝ) else 0 :=
            Finset.sum_image (fun a _ b _ hab ↦ star_injective hab)
          rw [hsum_img]
          exact hmap
        have hdiff := sum_order_Ioc_le_zetaZeroCount_sub le_rfl (by norm_num : (0 : ℝ) ≤ 11) sConj
        have hN0 : ExplicitPrimeAbundancy.zetaZeroCount 0 = 0 := by
          rw [ExplicitPrimeAbundancy.zetaZeroCount_eq]
          simp [show ∀ x : ℝ, ¬(0 < x ∧ x ≤ 0) from fun x h ↦ not_lt.mpr h.2 h.1]
        rw [hN0, Nat.cast_zero, sub_zero] at hdiff
        exact hconj_eq.trans (hdiff.trans zetaZeroCount_eleven_le)
    have hlog3 : 1 ≤ Real.log (|(n : ℝ)| + 3) := by
      have he3 : Real.exp 1 ≤ |(n : ℝ)| + 3 := by
        have h1 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
        linarith only [h1, abs_nonneg (n : ℝ)]
      exact (Real.le_log_iff_exp_le (by positivity)).mpr he3
    linarith only [hsum_36, hlog3]
  · push Not at hn_abs
    by_cases hn_pos : 11 ≤ n
    · have hn_ge10 : (10 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        linarith only [this]
      have hle :
          (∑ ρ ∈ s, if (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1 then
              (analyticOrderNatAt ξ ρ : ℝ) else 0) ≤
            ∑ ρ ∈ s, if (n : ℝ) - 1 < ρ.im ∧ ρ.im ≤ (n : ℝ) + 1 then
                (analyticOrderNatAt ξ ρ : ℝ) else 0 := by
        refine Finset.sum_le_sum fun ρ _ ↦ ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact (h2 ⟨by linarith only [h1.1], h1.2.le⟩).elim
        · exact Nat.cast_nonneg _
        · exact le_rfl
      have hdiff := sum_order_Ioc_le_zetaZeroCount_sub (by linarith only [hn_ge10])
        (by linarith only [hn_ge10] : (n : ℝ) - 1 ≤ (n : ℝ) + 1) s
      have hmv :
          (ExplicitPrimeAbundancy.zetaZeroCount ((n : ℝ) + 1) : ℝ) -
              (ExplicitPrimeAbundancy.zetaZeroCount ((n : ℝ) - 1) : ℝ) ≤
            10 * Real.log ((n : ℝ) + 1) + 42 :=
        zetaZeroCount_diff_unit_le hn_ge10 (by linarith only [hn_ge10]) (by norm_num)
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by linarith only [hn_ge10]
      have hlog_le : Real.log ((n : ℝ) + 1) ≤ Real.log (|(n : ℝ)| + 3) := by
        rw [abs_of_nonneg hn_nn]
        exact Real.log_le_log (by linarith only [hn_nn]) (by norm_num)
      have hlog14 : 2 ≤ Real.log (|(n : ℝ)| + 3) := by
        have he2 : Real.exp 2 ≤ |(n : ℝ)| + 3 := by
          have h8 : Real.exp 2 < 8 := by
            have he : Real.exp 1 < 2.72 := by linarith only [Real.exp_one_lt_d9]
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
            nlinarith only [he, Real.exp_pos 1]
          have h11 : (11 : ℝ) ≤ |(n : ℝ)| := by rw [abs_of_nonneg hn_nn]; exact_mod_cast hn_pos
          linarith only [h8, h11]
        exact (Real.le_log_iff_exp_le (by positivity)).mpr he2
      linarith only [hle, hdiff, hmv, hlog_le, hlog14]
    · have hgt : 10 < n ∨ 10 < -n := lt_abs.mp hn_abs
      have hn_neg : n ≤ -11 := by omega
      set k : ℤ := -n
      have hk11 : 11 ≤ k := by omega
      have hk_ge10 : (10 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (11 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk11
        linarith only [this]
      set sConj := s.image star
      have hconj_le :
          (∑ ρ ∈ s, if (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1 then
              (analyticOrderNatAt ξ ρ : ℝ) else 0) ≤
            ∑ ρ ∈ sConj, if (k : ℝ) - 1 < ρ.im ∧ ρ.im ≤ (k : ℝ) then
                (analyticOrderNatAt ξ ρ : ℝ) else 0 := by
        have hmap :
            (∑ ρ ∈ s, if (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1 then
                (analyticOrderNatAt ξ ρ : ℝ) else 0) ≤
              ∑ ρ ∈ s, if (k : ℝ) - 1 < (conj ρ).im ∧ (conj ρ).im ≤ (k : ℝ) then
                  (analyticOrderNatAt ξ (conj ρ) : ℝ) else 0 := by
          refine Finset.sum_le_sum fun ρ _ ↦ ?_
          rw [ExplicitPrimeAbundancy.analyticOrderNatAt_zetaEntireCompletion_conj_aux ρ]
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso
            have hk_eq : (k : ℝ) = -(n : ℝ) := by push_cast [k]; ring
            have him : (conj ρ).im = -ρ.im := by simp
            exact h2 ⟨by linarith only [h1.2, hk_eq, him], by linarith only [h1.1, hk_eq, him]⟩
          · exact Nat.cast_nonneg _
          · exact le_rfl
        have hsum_img :
            (∑ ρ ∈ sConj, if (k : ℝ) - 1 < ρ.im ∧ ρ.im ≤ (k : ℝ) then
                (analyticOrderNatAt ξ ρ : ℝ) else 0) =
              ∑ ρ ∈ s, if (k : ℝ) - 1 < (conj ρ).im ∧ (conj ρ).im ≤ (k : ℝ) then
                  (analyticOrderNatAt ξ (conj ρ) : ℝ) else 0 :=
          Finset.sum_image (fun a _ b _ hab ↦ star_injective hab)
        rw [hsum_img]
        exact hmap
      have hdiff := sum_order_Ioc_le_zetaZeroCount_sub (by linarith only [hk_ge10])
        (by linarith only [hk_ge10] : (k : ℝ) - 1 ≤ (k : ℝ)) sConj
      have hmv :
          (ExplicitPrimeAbundancy.zetaZeroCount (k : ℝ) : ℝ) -
              (ExplicitPrimeAbundancy.zetaZeroCount ((k : ℝ) - 1) : ℝ) ≤
            10 * Real.log (k : ℝ) + 42 :=
        zetaZeroCount_diff_unit_le hk_ge10 (by linarith only [hk_ge10]) (by norm_num)
      have hkn_abs : (k : ℝ) = |(n : ℝ)| := by
        have hn_R : (n : ℝ) ≤ 0 := by exact_mod_cast (by omega : n ≤ 0)
        push_cast [k]; rw [abs_of_nonpos hn_R]
      have hlog_le : Real.log (k : ℝ) ≤ Real.log (|(n : ℝ)| + 3) := by
        rw [hkn_abs]
        exact Real.log_le_log (by rw [← hkn_abs]; linarith only [hk_ge10]) (by norm_num)
      have hlog14 : 2 ≤ Real.log (|(n : ℝ)| + 3) := by
        have he2 : Real.exp 2 ≤ |(n : ℝ)| + 3 := by
          have h8 : Real.exp 2 < 8 := by
            have he : Real.exp 1 < 2.72 := by linarith only [Real.exp_one_lt_d9]
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
            nlinarith only [he, Real.exp_pos 1]
          have h11 : (11 : ℝ) ≤ |(n : ℝ)| := by rw [← hkn_abs]; exact_mod_cast hk11
          linarith only [h8, h11]
        exact (Real.le_log_iff_exp_le (by positivity)).mpr he2
      linarith only [hconj_le, hdiff, hmv, hlog_le, hlog14]

private lemma sum_inv_sq_add_two_le (M : ℕ) :
    ∑ k ∈ Finset.range M, (1 : ℝ) / ((k : ℝ) + 2) ^ 2 ≤ 1 := by
  have hterm : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ 2 ≤
      (-(1 / (((k + 1 : ℕ) : ℝ) + 1))) - (-(1 / ((k : ℝ) + 1))) := fun k ↦ by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk_succ : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
    rw [hk_succ]
    rw [show (-(1 / ((k : ℝ) + 2))) - (-(1 / ((k : ℝ) + 1))) =
        1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) by field_simp [hk1.ne', hk2.ne']; ring]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [hk1])
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range M) ↦ hterm k
  rw [Finset.sum_range_sub (fun k : ℕ ↦ -(1 / ((k : ℝ) + 1))) M] at hsum
  simp only [Nat.cast_zero, zero_add, div_one, sub_neg_eq_add] at hsum
  have hnonpos : -(1 / ((M : ℝ) + 1)) ≤ 0 := neg_nonpos.mpr (by positivity)
  linarith only [hsum, hnonpos]

private lemma sum_inv_mul_sqrt_add_two_le (M : ℕ) :
    ∑ k ∈ Finset.range M, (1 : ℝ) / (((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2)) ≤ 2 := by
  have hterm : ∀ k : ℕ, (1 : ℝ) / (((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2)) ≤
      (-(2 / Real.sqrt (((k + 1 : ℕ) : ℝ) + 1))) - (-(2 / Real.sqrt ((k : ℝ) + 1))) := fun k ↦ by
    have hk1 : (0 : ℝ) < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hk2 : (0 : ℝ) < Real.sqrt ((k : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq1 : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hsq2 : Real.sqrt ((k : ℝ) + 2) ^ 2 = (k : ℝ) + 2 := Real.sq_sqrt (by positivity)
    have hlt : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt ((k : ℝ) + 2) := Real.sqrt_le_sqrt (by linarith)
    have hk_succ : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
    rw [hk_succ]
    have hdiff_id : (-(2 / Real.sqrt ((k : ℝ) + 2))) - (-(2 / Real.sqrt ((k : ℝ) + 1))) =
        2 / (Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 2) *
          (Real.sqrt ((k : ℝ) + 2) + Real.sqrt ((k : ℝ) + 1))) := by
      have hne : Real.sqrt ((k : ℝ) + 2) + Real.sqrt ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hk1.ne', hk2.ne', hne]
      linarith only [hsq1, hsq2,
        show (Real.sqrt ((k : ℝ) + 2) - Real.sqrt ((k : ℝ) + 1)) *
            (Real.sqrt ((k : ℝ) + 2) + Real.sqrt ((k : ℝ) + 1)) =
          Real.sqrt ((k : ℝ) + 2) ^ 2 - Real.sqrt ((k : ℝ) + 1) ^ 2 by ring]
    rw [hdiff_id, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 2) *
        (Real.sqrt ((k : ℝ) + 2) + Real.sqrt ((k : ℝ) + 1)) ≤
        Real.sqrt ((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2) * (2 * Real.sqrt ((k : ℝ) + 2)) := by
      have hm1 : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 2) ≤
          Real.sqrt ((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right hlt hk2.le
      have hm2 : Real.sqrt ((k : ℝ) + 2) + Real.sqrt ((k : ℝ) + 1) ≤ 2 * Real.sqrt ((k : ℝ) + 2) := by
        linarith only [hlt]
      exact mul_le_mul hm1 hm2 (by positivity) (by positivity)
    have h2 : Real.sqrt ((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2) * (2 * Real.sqrt ((k : ℝ) + 2)) =
        2 * (((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2)) := by
      have hss : Real.sqrt ((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2) = (k : ℝ) + 2 :=
        Real.mul_self_sqrt (by positivity)
      calc Real.sqrt ((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2) * (2 * Real.sqrt ((k : ℝ) + 2))
          = ((k : ℝ) + 2) * (2 * Real.sqrt ((k : ℝ) + 2)) := by rw [hss]
        _ = 2 * (((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2)) := by ring
    linarith only [h1, h2]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range M) ↦ hterm k
  rw [Finset.sum_range_sub (fun k : ℕ ↦ -(2 / Real.sqrt ((k : ℝ) + 1))) M] at hsum
  simp only [Nat.cast_zero, zero_add, Real.sqrt_one, div_one, sub_neg_eq_add] at hsum
  have hnonpos : -(2 / Real.sqrt ((M : ℝ) + 1)) ≤ 0 := neg_nonpos.mpr (by positivity)
  linarith only [hsum, hnonpos]

private lemma log_succ_le_two_sqrt (d : ℕ) : Real.log ((d : ℝ) + 1) ≤ 2 * Real.sqrt (d : ℝ) := by
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have h1 : (d : ℝ) + 1 ≤ (1 + Real.sqrt (d : ℝ)) ^ 2 := by
    nlinarith only [Real.sq_sqrt hd_nn, Real.sqrt_nonneg (d : ℝ)]
  have h2 : 1 + Real.sqrt (d : ℝ) ≤ Real.exp (Real.sqrt (d : ℝ)) := by
    linarith only [Real.add_one_le_exp (Real.sqrt (d : ℝ))]
  have h3 : (1 + Real.sqrt (d : ℝ)) ^ 2 ≤ (Real.exp (Real.sqrt (d : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  have h4 : (Real.exp (Real.sqrt (d : ℝ))) ^ 2 = Real.exp (2 * Real.sqrt (d : ℝ)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  exact (Real.log_le_iff_le_exp (by positivity)).mpr (h1.trans (h3.trans_eq h4))

private lemma strip_weight_sum_le {n n₀ : ℤ} {s : Finset ℂ}
    (hs : ∀ ρ ∈ s, TauCeti.LFunctions.zetaEntireCompletion ρ = 0) (t₀ : ℝ)
    (ht₀ : (n₀ : ℝ) ≤ t₀ ∧ t₀ < (n₀ : ℝ) + 1) :
    (∑ ρ ∈ s, if (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1 then
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) / (1 + (t₀ - ρ.im) ^ 2)
      else 0) ≤
      (200 * (3 * Real.log (|t₀| + 2) + 2 * Real.sqrt ((n - n₀).natAbs : ℝ))) *
        (if (n - n₀).natAbs ≤ 1 then 1 else 2 / ((n - n₀).natAbs : ℝ) ^ 2) := by
  set d : ℕ := (n - n₀).natAbs
  have hd_abs : (d : ℝ) = |(n : ℝ) - (n₀ : ℝ)| := by
    rcases le_or_gt n₀ n with hle | hlt
    · have hz : (d : ℤ) = n - n₀ := by dsimp only [d]; omega
      have hr : (d : ℝ) = (n : ℝ) - (n₀ : ℝ) := by exact_mod_cast hz
      rw [hr, abs_of_nonneg (by linarith only [hr, (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))])]
    · have hz : (d : ℤ) = n₀ - n := by dsimp only [d]; omega
      have hr : (d : ℝ) = (n₀ : ℝ) - (n : ℝ) := by exact_mod_cast hz
      rw [hr, abs_sub_comm, abs_of_nonneg (by linarith only [hr, (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))])]
  have hden_ub : ∀ ρ : ℂ, (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1 →
      1 / (1 + (t₀ - ρ.im) ^ 2) ≤ if d ≤ 1 then 1 else 2 / (d : ℝ) ^ 2 := by
    intro ρ hρ
    by_cases hd : d ≤ 1
    · simp only [hd, ↓reduceIte]
      exact div_le_one_of_le₀ (by linarith only [sq_nonneg (t₀ - ρ.im)]) (by positivity)
    · simp only [hd, ↓reduceIte]
      have hd2 : 2 ≤ d := by omega
      have hdist : (d : ℝ) - 1 ≤ |t₀ - ρ.im| := by
        rcases le_or_gt n₀ n with hle | hlt
        · have hd_eq : (d : ℝ) = (n : ℝ) - (n₀ : ℝ) := by
            have hnn : (0 : ℝ) ≤ (n : ℝ) - (n₀ : ℝ) := by exact_mod_cast (show 0 ≤ n - n₀ by omega)
            rw [hd_abs, abs_of_nonneg hnn]
          have hsub : (d : ℝ) - 1 ≤ ρ.im - t₀ := by linarith only [hd_eq, hρ.1, ht₀.2]
          exact hsub.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
        · have hd_eq : (d : ℝ) = (n₀ : ℝ) - (n : ℝ) := by
            have hnp : (n : ℝ) - (n₀ : ℝ) ≤ 0 := by exact_mod_cast (show n - n₀ ≤ 0 by omega)
            rw [hd_abs, abs_of_nonpos hnp]
            ring
          have hsub : (d : ℝ) - 1 ≤ t₀ - ρ.im := by linarith only [hd_eq, hρ.2, ht₀.1]
          exact hsub.trans (le_abs_self _)
      have hsq : ((d : ℝ) - 1) ^ 2 ≤ (t₀ - ρ.im) ^ 2 := by
        have hnn : 0 ≤ (d : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
          linarith only [this]
        simpa only [sq_abs] using pow_le_pow_left₀ hnn hdist 2
      have hhalf : (d : ℝ) ^ 2 / 2 ≤ 1 + (d - 1 : ℝ) ^ 2 := by
        have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        nlinarith only [sq_nonneg ((d : ℝ) - 2)]
      have hden : (d : ℝ) ^ 2 / 2 ≤ 1 + (t₀ - ρ.im) ^ 2 := hhalf.trans (by linarith only [hsq])
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have h1 : 1 / (1 + (t₀ - ρ.im) ^ 2) ≤ 1 / ((d : ℝ) ^ 2 / 2) :=
        one_div_le_one_div_of_le (by positivity) hden
      linarith only [h1, show 1 / ((d : ℝ) ^ 2 / 2) = 2 / (d : ℝ) ^ 2 by ring]
  have hlog_n : Real.log (|(n : ℝ)| + 3) ≤ 3 * Real.log (|t₀| + 2) + 2 * Real.sqrt (d : ℝ) := by
    have hn_le : |(n : ℝ)| ≤ |t₀| + (d : ℝ) + 1 := by
      have htri1 : |(n : ℝ)| ≤ |(n : ℝ) - (n₀ : ℝ)| + |(n₀ : ℝ)| := by
        calc |(n : ℝ)| = |((n : ℝ) - (n₀ : ℝ)) + (n₀ : ℝ)| := by ring_nf
          _ ≤ |(n : ℝ) - (n₀ : ℝ)| + |(n₀ : ℝ)| := abs_add_le _ _
      have htri2 : |(n₀ : ℝ)| ≤ |t₀| + 1 := by
        have htn : |t₀ - (n₀ : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith only [ht₀.1], by linarith only [ht₀.2]⟩
        calc |(n₀ : ℝ)| = |t₀ - (t₀ - (n₀ : ℝ))| := by ring_nf
          _ ≤ |t₀| + |t₀ - (n₀ : ℝ)| := abs_sub _ _
          _ ≤ |t₀| + 1 := by linarith only [htn]
      linarith only [hd_abs, htri1, htri2]
    have hprod : |(n : ℝ)| + 3 ≤ (|t₀| + 4) * ((d : ℝ) + 1) := by
      nlinarith only [hn_le, abs_nonneg t₀, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    have hlog1 : Real.log (|(n : ℝ)| + 3) ≤ Real.log (|t₀| + 4) + Real.log ((d : ℝ) + 1) := by
      calc Real.log (|(n : ℝ)| + 3) ≤ Real.log ((|t₀| + 4) * ((d : ℝ) + 1)) :=
            Real.log_le_log (by positivity) hprod
        _ = Real.log (|t₀| + 4) + Real.log ((d : ℝ) + 1) := Real.log_mul (by positivity) (by positivity)
    have hlog2 : Real.log (|t₀| + 4) ≤ 3 * Real.log (|t₀| + 2) := by
      have hsq : |t₀| + 4 ≤ (|t₀| + 2) ^ 2 := by nlinarith only [abs_nonneg t₀]
      have h2l : Real.log (|t₀| + 4) ≤ 2 * Real.log (|t₀| + 2) := by
        calc Real.log (|t₀| + 4) ≤ Real.log ((|t₀| + 2) ^ 2) := Real.log_le_log (by positivity) hsq
          _ = 2 * Real.log (|t₀| + 2) := by rw [Real.log_pow, Nat.cast_ofNat]
      have hlnn : 0 ≤ Real.log (|t₀| + 2) := Real.log_nonneg (by linarith only [abs_nonneg t₀])
      linarith only [h2l, hlnn]
    linarith only [hlog1, hlog2, log_succ_le_two_sqrt d]
  have h1 :
      (∑ ρ ∈ s, if (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1 then
          (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) / (1 + (t₀ - ρ.im) ^ 2)
        else 0) ≤
        (if d ≤ 1 then 1 else 2 / (d : ℝ) ^ 2) *
          ∑ ρ ∈ s, if (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1 then
            (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ _ ↦ ?_
    by_cases h : (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1
    · simp only [h]
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right (hden_ub ρ h) (Nat.cast_nonneg _)
    · simp [h]
  have huc := unit_interval_zero_count_le n s hs
  have hfac_nn : 0 ≤ (if d ≤ 1 then (1 : ℝ) else 2 / (d : ℝ) ^ 2) := by
    split_ifs <;> positivity
  have h200 :
      (∑ ρ ∈ s, if (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1 then
          (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) else 0) ≤
        200 * (3 * Real.log (|t₀| + 2) + 2 * Real.sqrt (d : ℝ)) := by
    have hm : 200 * Real.log (|(n : ℝ)| + 3) ≤
        200 * (3 * Real.log (|t₀| + 2) + 2 * Real.sqrt (d : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_n (by norm_num)
    exact huc.trans hm
  exact h1.trans ((mul_le_mul_of_nonneg_left h200 hfac_nn).trans_eq (mul_comm _ _))

/-- **Unconditional unit-strip zero-density sum bound**: for every $T \ge 1$ and $t_0 \in \mathbb{R}$,
$\sum_{|\gamma| \le T} m_\rho / (1 + (t_0 - \gamma)^2) \le C \log(|t_0| + 2)$. -/
theorem exists_unit_strip_zero_sum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ t₀ : ℝ,
      ∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip T).toFinset,
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
          (1 + (t₀ - ρ.im) ^ 2) ≤ C * Real.log (|t₀| + 2) := by
  refine ⟨15000, by norm_num, fun T _ t₀ ↦ ?_⟩
  set hfinT := ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip T
  set s := hfinT.toFinset
  have hs : ∀ ρ ∈ s, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 := fun ρ hρ ↦
    (hfinT.mem_toFinset.mp hρ).1
  set n₀ : ℤ := ⌊t₀⌋
  have ht₀ : (n₀ : ℝ) ≤ t₀ ∧ t₀ < (n₀ : ℝ) + 1 := ⟨Int.floor_le t₀, Int.lt_floor_add_one t₀⟩
  set K : ℕ := ⌈T⌉₊ + 1
  set Nband : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hcov : ∀ ρ ∈ s, ∃ n ∈ Nband, (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1 := by
    intro ρ hρ
    refine ⟨⌊ρ.im⌋, Finset.mem_Icc.mpr ?_, Int.floor_le ρ.im, Int.lt_floor_add_one ρ.im⟩
    have hρT : |ρ.im| ≤ T := (hfinT.mem_toFinset.mp hρ).2
    have hTK : T + 1 ≤ (K : ℝ) := by
      have hceil : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
      have h1 : (⌈T⌉₊ : ℝ) + 1 = (K : ℝ) := by push_cast [K]; rfl
      linarith only [hceil, h1]
    have hfl_hi : ⌊ρ.im⌋ ≤ (K : ℤ) := by
      rw [← Int.cast_le (R := ℝ), Int.cast_natCast]
      exact (Int.floor_le ρ.im).trans ((abs_le.mp hρT).2.trans (by linarith only [hTK]))
    have hfl_lo : -(K : ℤ) ≤ ⌊ρ.im⌋ := by
      rw [← Int.cast_le (R := ℝ), Int.cast_neg, Int.cast_natCast]
      have h1 : -(K : ℝ) ≤ ρ.im - 1 := by linarith only [(abs_le.mp hρT).1, hTK]
      exact h1.trans (Int.sub_one_lt_floor ρ.im).le
    exact ⟨hfl_lo, hfl_hi⟩
  have hpart :
      ∑ ρ ∈ s, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
          (1 + (t₀ - ρ.im) ^ 2) ≤
        ∑ n ∈ Nband, ∑ ρ ∈ s, if (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1 then
          (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) / (1 + (t₀ - ρ.im) ^ 2)
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ρ hρ ↦ ?_
    obtain ⟨n, hn, hcond⟩ := hcov ρ hρ
    exact Finset.single_le_sum (f := fun m : ℤ ↦
      if (m : ℝ) ≤ ρ.im ∧ ρ.im < (m : ℝ) + 1 then
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) / (1 + (t₀ - ρ.im) ^ 2)
      else 0) (fun m _ ↦ by split_ifs <;> positivity) hn |>.trans' (by simp [hcond])
  set D : ℕ := Nband.sup (fun n ↦ (n - n₀).natAbs) + 1
  have hpair : ∀ n ∈ Nband, (n - n₀).natAbs ∈ Finset.range (D + 2) := fun n hn ↦ by
    have h1 : (n - n₀).natAbs ≤ Nband.sup (fun m : ℤ ↦ (m - n₀).natAbs) :=
      Finset.le_sup (f := fun m : ℤ ↦ (m - n₀).natAbs) hn
    have h2 : (n - n₀).natAbs ≤ D := h1.trans (Nat.le_succ _)
    exact Finset.mem_range.mpr (by omega)
  have hgroup :
      (∑ n ∈ Nband, ∑ ρ ∈ s, if (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1 then
          (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) / (1 + (t₀ - ρ.im) ^ 2)
        else 0) ≤
        ∑ d ∈ Finset.range (D + 2),
          2 * (200 * (3 * Real.log (|t₀| + 2) + 2 * Real.sqrt (d : ℝ))) *
            (if d ≤ 1 then 1 else 2 / (d : ℝ) ^ 2) := by
    have h1 := Finset.sum_le_sum (s := Nband) fun n _ ↦ strip_weight_sum_le hs t₀ ht₀ (n := n)
    have hsplit_d : ∀ d : ℕ, (Nband.filter fun n ↦ (n - n₀).natAbs = d).card ≤ 2 := fun d ↦ by
      have hsub : Nband.filter (fun n ↦ (n - n₀).natAbs = d) ⊆ {n₀ + d, n₀ - d} := by
        intro n hn
        have heq := (Finset.mem_filter.mp hn).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    calc ∑ n ∈ Nband, ∑ ρ ∈ s, _
        ≤ ∑ n ∈ Nband, (200 * (3 * Real.log (|t₀| + 2) + 2 * Real.sqrt ((n - n₀).natAbs : ℝ))) *
            (if (n - n₀).natAbs ≤ 1 then 1 else 2 / ((n - n₀).natAbs : ℝ) ^ 2) := h1
      _ = ∑ d ∈ Finset.range (D + 2),
            ∑ _n ∈ Nband.filter (fun n ↦ (n - n₀).natAbs = d),
              (200 * (3 * Real.log (|t₀| + 2) + 2 * Real.sqrt (d : ℝ))) *
                (if d ≤ 1 then 1 else 2 / (d : ℝ) ^ 2) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun n : ℤ ↦ (n - n₀).natAbs) hpair]
          refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun n hn ↦ ?_
          rw [(Finset.mem_filter.mp hn).2]
      _ ≤ ∑ d ∈ Finset.range (D + 2),
            2 * (200 * (3 * Real.log (|t₀| + 2) + 2 * Real.sqrt (d : ℝ))) *
              (if d ≤ 1 then 1 else 2 / (d : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Nband.filter fun n ↦ (n - n₀).natAbs = d).card : ℝ) ≤ 2 := by
            exact_mod_cast hsplit_d d
          have hterm_nn : 0 ≤ (200 * (3 * Real.log (|t₀| + 2) + 2 * Real.sqrt (d : ℝ))) *
              (if d ≤ 1 then 1 else 2 / (d : ℝ) ^ 2) := by
            have hlog_nn : 0 ≤ Real.log (|t₀| + 2) :=
              Real.log_nonneg (by linarith only [abs_nonneg t₀])
            have hsq_nn : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
            split_ifs <;> positivity
          linarith only [mul_le_mul_of_nonneg_right hcard hterm_nn,
            show 2 * (200 * (3 * Real.log (|t₀| + 2) + 2 * Real.sqrt (d : ℝ))) *
                (if d ≤ 1 then 1 else 2 / (d : ℝ) ^ 2) =
              2 * ((200 * (3 * Real.log (|t₀| + 2) + 2 * Real.sqrt (d : ℝ))) *
                (if d ≤ 1 then 1 else 2 / (d : ℝ) ^ 2)) by ring]
  have hshift_D :
      ∑ d ∈ Finset.range (D + 2),
          2 * (200 * (3 * Real.log (|t₀| + 2) + 2 * Real.sqrt (d : ℝ))) *
            (if d ≤ 1 then 1 else 2 / (d : ℝ) ^ 2) =
        (2 * (200 * (3 * Real.log (|t₀| + 2) + 2 * Real.sqrt 0)) * 1 +
          2 * (200 * (3 * Real.log (|t₀| + 2) + 2 * Real.sqrt 1)) * 1) +
          ∑ k ∈ Finset.range D,
            2 * (200 * (3 * Real.log (|t₀| + 2) + 2 * Real.sqrt ((k : ℝ) + 2))) *
              (2 / ((k : ℝ) + 2) ^ 2) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.cast_zero, Nat.zero_le, ↓reduceIte, Real.sqrt_zero, mul_zero, add_zero,
      le_refl, Real.sqrt_one]
    have htail :
        (∑ x ∈ Finset.range D,
            2 * (200 * (3 * Real.log (|t₀| + 2) + 2 * Real.sqrt ((x + 1 + 1 : ℕ) : ℝ))) *
              (if x + 1 + 1 ≤ 1 then 1 else 2 / ((x + 1 + 1 : ℕ) : ℝ) ^ 2)) =
          ∑ k ∈ Finset.range D,
            2 * (200 * (3 * Real.log (|t₀| + 2) + 2 * Real.sqrt ((k : ℝ) + 2))) *
              (2 / ((k : ℝ) + 2) ^ 2) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [show ¬(k + 1 + 1 ≤ 1) by omega, ↓reduceIte]
      push_cast
      have hcast : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
      rw [hcast]
    rw [htail]
    simp only [Nat.zero_add, Nat.cast_one, Real.sqrt_one]
    ring
  have htail_sum :
      (∑ k ∈ Finset.range D,
          2 * (200 * (3 * Real.log (|t₀| + 2) + 2 * Real.sqrt ((k : ℝ) + 2))) *
            (2 / ((k : ℝ) + 2) ^ 2)) ≤
        2400 * Real.log (|t₀| + 2) + 3200 := by
    have hsplit : (fun k : ℕ ↦
        2 * (200 * (3 * Real.log (|t₀| + 2) + 2 * Real.sqrt ((k : ℝ) + 2))) *
          (2 / ((k : ℝ) + 2) ^ 2)) =
        fun k : ℕ ↦
          (2400 * Real.log (|t₀| + 2)) * (1 / ((k : ℝ) + 2) ^ 2) +
            1600 * (1 / (((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2))) := by
      ext k
      have hk2 : 0 < (k : ℝ) + 2 := by positivity
      have hss : Real.sqrt ((k : ℝ) + 2) / ((k : ℝ) + 2) ^ 2 =
          1 / (((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2)) := by
        have hsq : Real.sqrt ((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2) = (k : ℝ) + 2 :=
          Real.mul_self_sqrt hk2.le
        field_simp [(Real.sqrt_pos.mpr hk2).ne']
        nlinarith only [hsq]
      calc 2 * (200 * (3 * Real.log (|t₀| + 2) + 2 * Real.sqrt ((k : ℝ) + 2))) *
            (2 / ((k : ℝ) + 2) ^ 2)
          = (2400 * Real.log (|t₀| + 2)) * (1 / ((k : ℝ) + 2) ^ 2) +
              1600 * (Real.sqrt ((k : ℝ) + 2) / ((k : ℝ) + 2) ^ 2) := by ring
        _ = (2400 * Real.log (|t₀| + 2)) * (1 / ((k : ℝ) + 2) ^ 2) +
              1600 * (1 / (((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2))) := by rw [hss]
    rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hlog_nn : 0 ≤ Real.log (|t₀| + 2) := Real.log_nonneg (by linarith only [abs_nonneg t₀])
    have h1 := mul_le_mul_of_nonneg_left (sum_inv_sq_add_two_le D) (by positivity : 0 ≤ 2400 * Real.log (|t₀| + 2))
    have h2 := mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_add_two_le D) (by norm_num : (0 : ℝ) ≤ 1600)
    linarith only [h1, h2]
  have hlog2 : 1 / 2 ≤ Real.log (|t₀| + 2) := by
    have h1 : 1 / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    exact h1.trans (Real.log_le_log (by norm_num) (by linarith only [abs_nonneg t₀]))
  have hhead : 2 * (200 * (3 * Real.log (|t₀| + 2) + 2 * Real.sqrt 0)) * 1 +
      2 * (200 * (3 * Real.log (|t₀| + 2) + 2 * Real.sqrt 1)) * 1 =
      2400 * Real.log (|t₀| + 2) + 800 := by
    simp only [Real.sqrt_zero, Real.sqrt_one]; ring
  linarith only [hpart, hgroup, hshift_D, htail_sum, hhead, hlog2]

/-! ### 3. Selberg's $L^2$ Hann-Difference Mean-Square Bound under RH -/

private lemma exp_sub_one_le_three_mul {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Real.exp η - 1 ≤ 3 * η := by
  by_cases h0 : η = 0
  · subst h0; simp
  · have hpos : 0 < η := lt_of_le_of_ne hη0 (Ne.symm h0)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hpos
      continuous_exp.continuousOn (fun t _ ↦ Real.hasDerivAt_exp t)
    have hc1 : Real.exp c ≤ 3 := by
      have h1 : Real.exp c ≤ Real.exp 1 := Real.exp_le_exp.mpr (hc.2.le.trans hη1)
      linarith only [h1, Real.exp_one_lt_d9]
    have heq : Real.exp η - 1 = Real.exp c * η := by
      have hdiv : (Real.exp η - Real.exp 0) / (η - 0) = Real.exp c := hslope.symm
      rw [Real.exp_zero, sub_zero] at hdiv
      calc Real.exp η - 1 = ((Real.exp η - 1) / η) * η := (div_mul_cancel₀ _ hpos.ne').symm
        _ = Real.exp c * η := by rw [hdiv]
    nlinarith only [heq, hc1, hpos]

private lemma log_sq_div_sq_tail_step (n : ℕ) (hn : 10 ≤ n) :
    (Real.log ((n : ℝ) + 3)) ^ 2 / ((n : ℝ) + 3) ^ 2 ≤
      (((Real.log ((n : ℝ) + 2)) ^ 2 + 2 * Real.log ((n : ℝ) + 2) + 2) / ((n : ℝ) + 2)) -
        (((Real.log ((n : ℝ) + 3)) ^ 2 + 2 * Real.log ((n : ℝ) + 3) + 2) / ((n : ℝ) + 3)) := by
  set h : ℝ → ℝ := fun u ↦ ((Real.log u) ^ 2 + 2 * Real.log u + 2) / u
  have hn2 : (12 : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (by omega : 12 ≤ n + 2)
  have hderiv : ∀ u ∈ Set.Ioo ((n : ℝ) + 2) ((n : ℝ) + 3),
      HasDerivAt h (-(Real.log u) ^ 2 / u ^ 2) u := by
    intro u hu
    have hu_pos : 0 < u := by linarith only [hn2, hu.1]
    have hlog := Real.hasDerivAt_log hu_pos.ne'
    have hnum : HasDerivAt (fun t : ℝ ↦ (Real.log t) ^ 2 + 2 * Real.log t + 2)
        (2 * Real.log u * (1 / u) + 2 * (1 / u)) u := by
      convert (((hlog.pow 2).add (hlog.const_mul 2)).add_const 2) using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, one_div]
    have hq : HasDerivAt (fun t : ℝ ↦ ((Real.log t) ^ 2 + 2 * Real.log t + 2) / t)
        (((2 * Real.log u * (1 / u) + 2 * (1 / u)) * u -
          ((Real.log u) ^ 2 + 2 * Real.log u + 2) * 1) / u ^ 2) u :=
      hnum.div (hasDerivAt_id u) hu_pos.ne'
    convert hq using 1
    field_simp [hu_pos.ne']
    ring
  have hcont : ContinuousOn h (Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3)) := by
    intro u hu
    have hu_pos : 0 < u := by linarith only [hn2, hu.1]
    exact (((((Real.continuousAt_log hu_pos.ne').pow 2).add
      (continuousAt_const.mul (Real.continuousAt_log hu_pos.ne'))).add continuousAt_const).div
      continuousAt_id hu_pos.ne').continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h _ (by linarith only [hn2]) hcont hderiv
  have hc_pos : 0 < c := by linarith only [hn2, hc.1]
  have heq : h ((n : ℝ) + 2) - h ((n : ℝ) + 3) = (Real.log c) ^ 2 / c ^ 2 := by
    have hdiff1 : ((n : ℝ) + 3) - ((n : ℝ) + 2) = 1 := by ring
    rw [hdiff1, div_one, neg_div] at hslope
    linarith only [hslope]
  have hlog_anti : Real.log ((n : ℝ) + 3) / ((n : ℝ) + 3) ≤ Real.log c / c := by
    set q : ℝ → ℝ := fun u ↦ Real.log u / u
    have hq_deriv : ∀ u ∈ Set.Ioo c ((n : ℝ) + 3),
        HasDerivAt q ((1 - Real.log u) / u ^ 2) u := by
      intro u hu
      have hu_pos : 0 < u := by linarith only [hc_pos, hu.1]
      have hdiv := (Real.hasDerivAt_log hu_pos.ne').div (hasDerivAt_id' u) hu_pos.ne'
      convert hdiv using 1
      field_simp [hu_pos.ne']
    have hq_cont : ContinuousOn q (Set.Icc c ((n : ℝ) + 3)) := by
      have hlogc : ContinuousOn Real.log (Set.Icc c ((n : ℝ) + 3)) :=
        continuousOn_id.log fun u hu ↦ (by linarith only [hc_pos, hu.1] : u ≠ 0)
      exact hlogc.div continuousOn_id fun u hu ↦ (by linarith only [hc_pos, hu.1] : u ≠ 0)
    obtain ⟨d, hd, hqs⟩ := exists_hasDerivAt_eq_slope q _ hc.2 hq_cont hq_deriv
    have hd_e : Real.exp 1 ≤ d := by
      have he3 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
      linarith only [he3, hn2, hc.1, hd.1]
    have h1_log : 1 - Real.log d ≤ 0 := by
      have : 1 ≤ Real.log d := (Real.le_log_iff_exp_le (by linarith only [hc_pos, hd.1])).mpr hd_e
      linarith only [this]
    have hd_pos : 0 < d := by linarith only [hc_pos, hd.1]
    have hneg : (q ((n : ℝ) + 3) - q c) / (((n : ℝ) + 3) - c) ≤ 0 := by
      rw [← hqs]; exact div_nonpos_of_nonpos_of_nonneg h1_log (sq_nonneg d)
    have hsub_pos : 0 < ((n : ℝ) + 3) - c := sub_pos.mpr hc.2
    have hq_sub : q ((n : ℝ) + 3) - q c ≤ 0 := by
      calc q ((n : ℝ) + 3) - q c = ((q ((n : ℝ) + 3) - q c) / (((n : ℝ) + 3) - c)) * (((n : ℝ) + 3) - c) :=
            (div_mul_cancel₀ _ hsub_pos.ne').symm
        _ ≤ 0 * (((n : ℝ) + 3) - c) := mul_le_mul_of_nonneg_right hneg hsub_pos.le
        _ = 0 := zero_mul _
    exact sub_nonpos.mp hq_sub
  have hlog3_nn : 0 ≤ Real.log ((n : ℝ) + 3) / ((n : ℝ) + 3) :=
    div_nonneg (Real.log_nonneg (by linarith only [hn2])) (by positivity)
  have hsq_le : (Real.log ((n : ℝ) + 3)) ^ 2 / ((n : ℝ) + 3) ^ 2 ≤ (Real.log c) ^ 2 / c ^ 2 := by
    rw [← div_pow, ← div_pow]
    exact pow_le_pow_left₀ hlog3_nn hlog_anti 2
  exact hsq_le.trans_eq heq.symm

private lemma zetaZeroCount_coarse_le {T : ℝ} (hT : 10 ≤ T) :
    (ExplicitPrimeAbundancy.zetaZeroCount T : ℝ) ≤ T * Real.log T + 22 := by
  have h1 := (abs_le.mp (ExplicitPrimeAbundancy.abs_zetaZeroCount_sub_main_le hT)).2
  have hT_pos : 0 < T := by linarith only [hT]
  have hT_2pi : 1 ≤ T / (2 * π) := by
    rw [one_le_div (by positivity)]; linarith only [Real.pi_lt_d4, hT]
  have hlog_le : Real.log (T / (2 * π)) ≤ Real.log T :=
    Real.log_le_log (by positivity) (div_le_self hT_pos.le (by linarith only [Real.pi_gt_three]))
  have hmain_le : (T / (2 * π)) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8 ≤
      (T / (2 * π)) * Real.log T + 7 / 8 := by
    have hneg : 0 ≤ T / (2 * π) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlog_le hneg
    linarith only [hmul, hneg]
  have hpi6 : (T / (2 * π)) + 4 ≤ T := by
    have h1' : T / (2 * π) ≤ T / 6 :=
      div_le_div_of_nonneg_left hT_pos.le (by norm_num) (by linarith only [Real.pi_gt_three])
    linarith only [h1', hT]
  have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith only [hT])
  have hcomb : (T / (2 * π) + 4) * Real.log T ≤ T * Real.log T :=
    mul_le_mul_of_nonneg_right hpi6 hlog_nn
  linarith only [h1, hmain_le, hcomb]

private lemma hann_two_band_zero_sum_le (hRH : RiemannHypothesis) {L η T : ℝ}
    (hL : 0 < L) (hη_pos : 0 < η) (hη1 : η ≤ 1) (_hT : 1 ≤ T) :
    ∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip T).toFinset,
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
          ‖(Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)‖ ^ 2 *
          Real.log (|ρ.im| + 2) ≤
      5000000 * η * (Real.log (2 / η)) ^ 2 := by
  set hfinT := ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip T
  set s := hfinT.toFinset
  have hs : ∀ ρ ∈ s, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 := fun ρ hρ ↦
    (hfinT.mem_toFinset.mp hρ).1
  have hρ_re : ∀ ρ ∈ s, ρ.re = 1 / 2 ∧ ρ ≠ 0 ∧ ρ.im ≠ 0 := fun ρ hρ ↦ by
    have hξ0 := hs ρ hρ
    obtain ⟨hre0, hre1, hζ0⟩ := ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero hξ0
    have hnt : ¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, rfl⟩
      have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      linarith only [hre0, hre]
    have hne1 : ρ ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hre1; exact lt_irrefl 1 hre1
    have hhalf := hRH ρ hζ0 hnt hne1
    have hne0 : ρ ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hre0; exact lt_irrefl 0 hre0
    have him : ρ.im ≠ 0 := fun him0 ↦
      ExplicitPrimeAbundancy.zetaEntireCompletion_ne_zero_of_im_eq_zero_aux him0 hξ0
    exact ⟨hhalf, hne0, him⟩
  have hLap : ∀ ρ ∈ s, ‖ExplicitPrimeAbundancy.hannLaplace L ρ‖ ≤ 1 := fun ρ hρ ↦
    ExplicitPrimeAbundancy.norm_hannLaplace_le_of_re_nonneg hL (by linarith only [(hρ_re ρ hρ).1])
  have ha_lo : ∀ ρ ∈ s,
      ‖(Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)‖ ≤ 3 * η := by
    intro ρ hρ
    obtain ⟨hre, hne0, _⟩ := hρ_re ρ hρ
    have hrew : (Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ) =
        (((Real.exp η : ℂ) ^ ρ - (1 : ℂ) ^ ρ) / ρ) * ExplicitPrimeAbundancy.hannLaplace L ρ := by
      have hcp : (Real.exp η : ℂ) ^ ρ = Complex.exp (ρ * (η : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos η).ne'),
          ← Complex.ofReal_log (Real.exp_pos η).le, Real.log_exp, mul_comm]
      rw [Complex.one_cpow, hcp]
      ring
    rw [hrew, norm_mul]
    have h1 := norm_cpow_sub_cpow_div_le zero_lt_one (Real.one_le_exp hη_pos.le) hne0 hre
    rw [Real.sqrt_one, div_one] at h1
    have h2 : ‖((Real.exp η : ℂ) ^ ρ - (1 : ℂ) ^ ρ) / ρ‖ ≤ 3 * η :=
      h1.trans (exp_sub_one_le_three_mul hη_pos.le hη1)
    exact (mul_le_mul_of_nonneg_right (h1.trans (exp_sub_one_le_three_mul hη_pos.le hη1))
      (norm_nonneg _)).trans (mul_le_of_le_one_right (by positivity) (hLap ρ hρ))
  have ha_hi : ∀ ρ ∈ s,
      ‖(Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)‖ ≤ 3 / |ρ.im| := by
    intro ρ hρ
    obtain ⟨hre, _, him⟩ := hρ_re ρ hρ
    have him_pos : 0 < |ρ.im| := abs_pos.mpr him
    have hnum : ‖Complex.exp (ρ * (η : ℂ)) - 1‖ ≤ 3 := by
      have htri := norm_sub_le (Complex.exp (ρ * (η : ℂ))) 1
      have hre_le : (ρ * (η : ℂ)).re ≤ 1 / 2 := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hre]
        linarith only [hη1]
      have hexp_norm : ‖Complex.exp (ρ * (η : ℂ))‖ ≤ 2 := by
        rw [Complex.norm_exp]
        have h1 : Real.exp (ρ * (η : ℂ)).re ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr hre_le
        have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
          have he : Real.exp 1 < 4 := by linarith only [Real.exp_one_lt_d9]
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
          nlinarith only [he, hsq, Real.exp_pos (1 / 2 : ℝ)]
        linarith only [h1, h2]
      linarith only [htri, hexp_norm, show ‖(1 : ℂ)‖ = 1 by simp]
    have hden : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have hρ_pos : 0 < ‖ρ‖ := lt_of_lt_of_le him_pos hden
    calc ‖(Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)‖
        = ‖Complex.exp (ρ * (η : ℂ)) - 1‖ * (‖ExplicitPrimeAbundancy.hannLaplace L ρ‖ / ‖ρ‖) := by
          rw [norm_mul, norm_div]
      _ ≤ 3 * (1 / |ρ.im|) := by
          gcongr; exact hLap ρ hρ
      _ = 3 / |ρ.im| := by ring
  set Y : ℝ := max 10 (1 / η)
  have hY10 : 10 ≤ Y := le_max_left _ _
  have hY_eta : 1 / η ≤ Y := le_max_right _ _
  have hY_pos : 0 < Y := by positivity
  set sLo := s.filter (fun ρ ↦ |ρ.im| ≤ Y)
  set sHi := s.filter (fun ρ ↦ Y < |ρ.im|)
  have hsplit :
      (∑ ρ ∈ s, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
          ‖(Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)‖ ^ 2 *
          Real.log (|ρ.im| + 2)) =
        (∑ ρ ∈ sLo, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
            ‖(Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)‖ ^ 2 *
            Real.log (|ρ.im| + 2)) +
          ∑ ρ ∈ sHi, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
            ‖(Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)‖ ^ 2 *
            Real.log (|ρ.im| + 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun ρ ↦ |ρ.im| ≤ Y)]
    congr 1; refine Finset.sum_congr (by ext; simp [sHi]) fun _ _ ↦ rfl
  have hLo_le :
      (∑ ρ ∈ sLo, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
          ‖(Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)‖ ^ 2 *
          Real.log (|ρ.im| + 2)) ≤
        20000 * η * (Real.log (2 / η)) ^ 2 := by
    have hterm : ∀ ρ ∈ sLo,
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
            ‖(Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)‖ ^ 2 *
            Real.log (|ρ.im| + 2) ≤
          (9 * η ^ 2 * Real.log (Y + 2)) *
            (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) := by
      intro ρ hρ
      have hρs := (Finset.mem_filter.mp hρ).1
      have hρY := (Finset.mem_filter.mp hρ).2
      have h1 : ‖_‖ ^ 2 ≤ (3 * η) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (ha_lo ρ hρs) 2
      have h2 : Real.log (|ρ.im| + 2) ≤ Real.log (Y + 2) :=
        Real.log_le_log (by positivity) (by linarith only [hρY])
      have h3 : ‖_‖ ^ 2 * Real.log (|ρ.im| + 2) ≤ (9 * η ^ 2) * Real.log (Y + 2) :=
        mul_le_mul (by linarith only [h1]) h2 (Real.log_nonneg (by linarith only [abs_nonneg ρ.im]))
          (by positivity)
      calc (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) * _ * _
          = (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) * (_ * _) := by ring
        _ ≤ (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
              ((9 * η ^ 2) * Real.log (Y + 2)) :=
            mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
        _ = (9 * η ^ 2 * Real.log (Y + 2)) * _ := by ring
    have hcnt : (∑ ρ ∈ sLo, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ)) ≤
        2 * (Y * Real.log Y + 22) := by
      set sLoPos := sLo.filter (fun ρ ↦ 0 < ρ.im)
      set sLoNeg := sLo.filter (fun ρ ↦ ρ.im < 0)
      have hdisj : Disjoint sLoPos sLoNeg := Finset.disjoint_left.mpr fun ρ h1 h2 ↦
        not_lt.mpr (Finset.mem_filter.mp h1).2.le (Finset.mem_filter.mp h2).2
      have hunion : sLo = sLoPos ∪ sLoNeg := by
        ext ρ
        simp only [Finset.mem_union, sLoPos, sLoNeg, Finset.mem_filter]
        constructor
        · intro h
          have him := (hρ_re ρ (Finset.mem_filter.mp h).1).2.2
          rcases lt_or_gt_of_ne him with hn | hp
          · exact Or.inr ⟨h, hn⟩
          · exact Or.inl ⟨h, hp⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hpos_le : ∑ ρ ∈ sLoPos, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) ≤
          Y * Real.log Y + 22 := by
        have h1 : ∑ ρ ∈ sLoPos, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) =
            ∑ ρ ∈ sLoPos, if 0 < ρ.im ∧ ρ.im ≤ Y then
              (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
          have hp := (Finset.mem_filter.mp hρ).2
          have hY := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2
          simp only [hp, (le_abs_self ρ.im).trans hY, and_self, ↓reduceIte]
        have hdiff := sum_order_Ioc_le_zetaZeroCount_sub le_rfl hY_pos.le sLoPos
        have hN0 : ExplicitPrimeAbundancy.zetaZeroCount 0 = 0 := by
          rw [ExplicitPrimeAbundancy.zetaZeroCount_eq]
          simp [show ∀ x : ℝ, ¬(0 < x ∧ x ≤ 0) from fun x h ↦ not_lt.mpr h.2 h.1]
        rw [h1]
        have hc := zetaZeroCount_coarse_le hY10
        rw [hN0, Nat.cast_zero, sub_zero] at hdiff
        exact hdiff.trans hc
      have hneg_le : ∑ ρ ∈ sLoNeg, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) ≤
          Y * Real.log Y + 22 := by
        set sNegConj := sLoNeg.image star
        have himg :
            (∑ ρ ∈ sLoNeg, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ)) =
              ∑ ρ ∈ sNegConj, if 0 < ρ.im ∧ ρ.im ≤ Y then
                (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) else 0 := by
          rw [Finset.sum_image (fun a _ b _ hab ↦ star_injective hab)]
          refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
          have h1 := (Finset.mem_filter.mp hρ).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2
          have him : (star ρ).im = -ρ.im := by simp
          have hc_im : 0 < (star ρ).im ∧ (star ρ).im ≤ Y :=
            ⟨by linarith only [him, h1], by rw [abs_of_neg h1] at h2; linarith only [him, h2]⟩
          simp only [hc_im, and_self, ↓reduceIte]
          exact congrArg Nat.cast (ExplicitPrimeAbundancy.analyticOrderNatAt_zetaEntireCompletion_conj_aux ρ).symm
        have hdiff := sum_order_Ioc_le_zetaZeroCount_sub le_rfl hY_pos.le sNegConj
        have hN0 : ExplicitPrimeAbundancy.zetaZeroCount 0 = 0 := by
          rw [ExplicitPrimeAbundancy.zetaZeroCount_eq]
          simp [show ∀ x : ℝ, ¬(0 < x ∧ x ≤ 0) from fun x h ↦ not_lt.mpr h.2 h.1]
        rw [himg]
        rw [hN0, Nat.cast_zero, sub_zero] at hdiff
        exact hdiff.trans (zetaZeroCount_coarse_le hY10)
      rw [hunion, Finset.sum_union hdisj]
      linarith only [hpos_le, hneg_le]
    have hlogY : 2 ≤ Real.log Y := by
      have he2 : Real.exp 2 < 8 := by
        have he : Real.exp 1 < 2.72 := by linarith only [Real.exp_one_lt_d9]
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith only [he, Real.exp_pos 1]
      exact (Real.le_log_iff_exp_le hY_pos).mpr (by linarith only [he2, hY10])
    have hcnt2 : 2 * (Y * Real.log Y + 22) ≤ 6 * Y * Real.log Y := by
      have h22 : 22 ≤ 2 * Y * Real.log Y := by nlinarith only [hY10, hlogY]
      linarith only [h22]
    have hlog_eta : Real.log (2 / η) ≥ 1 / 2 := by
      have h1 : 1 / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      exact h1.trans (Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hη_pos]; linarith only [hη1]))
    have hprod_eta : 54 * η ^ 2 * Y * Real.log Y * Real.log (Y + 2) ≤ 20000 * η * (Real.log (2 / η)) ^ 2 := by
      by_cases hη10 : η ≤ 1 / 10
      · have hY_eq : Y = 1 / η := max_eq_right (by rw [le_div_iff₀ hη_pos]; linarith only [hη10])
        rw [hY_eq]
        have hηY : η ^ 2 * (1 / η) = η := by field_simp [hη_pos.ne']
        have hlog1 : Real.log (1 / η) ≤ Real.log (2 / η) :=
          Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hη_pos.le)
        have hlog2 : Real.log (1 / η + 2) ≤ Real.log (2 / η) := by
          refine Real.log_le_log (by positivity) ?_
          have : 2 ≤ 1 / η := by rw [le_div_iff₀ hη_pos]; linarith only [hη10]
          linarith only [this, show 1 / η + 1 / η = 2 / η by ring]
        have hlog1_nn : 0 ≤ Real.log (1 / η) :=
          Real.log_nonneg (by rw [one_le_div hη_pos]; linarith only [hη10])
        have hlog2_nn : 0 ≤ Real.log (1 / η + 2) :=
          Real.log_nonneg (by linarith only [show (0 : ℝ) < 1 / η by positivity])
        have hmul_log : Real.log (1 / η) * Real.log (1 / η + 2) ≤ (Real.log (2 / η)) ^ 2 := by
          rw [sq]; exact mul_le_mul hlog1 hlog2 hlog2_nn (by positivity)
        calc 54 * η ^ 2 * (1 / η) * Real.log (1 / η) * Real.log (1 / η + 2)
            = 54 * (η ^ 2 * (1 / η)) * (Real.log (1 / η) * Real.log (1 / η + 2)) := by ring
          _ = 54 * η * (Real.log (1 / η) * Real.log (1 / η + 2)) := by rw [hηY]
          _ ≤ 54 * η * (Real.log (2 / η)) ^ 2 := mul_le_mul_of_nonneg_left hmul_log (by positivity)
          _ ≤ 20000 * η * (Real.log (2 / η)) ^ 2 := by gcongr; norm_num
      · push Not at hη10
        have hY_eq : Y = 10 := max_eq_left (by rw [div_le_iff₀ hη_pos]; linarith only [hη10])
        rw [hY_eq]
        have hlog12 : Real.log 10 * Real.log 12 ≤ 9 := by
          have h1 : Real.log 10 ≤ 3 := by
            have he3 : (10 : ℝ) ≤ Real.exp 3 := by
              have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
              have h2 : (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
              have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
              linarith only [h2, h3, show (10 : ℝ) ≤ (2.7 : ℝ) ^ 3 by norm_num]
            exact (Real.log_le_iff_le_exp (by norm_num)).mpr he3
          have h2 : Real.log 12 ≤ 3 := by
            have he3 : (12 : ℝ) ≤ Real.exp 3 := by
              have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
              have h2 : (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
              have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
              linarith only [h2, h3, show (12 : ℝ) ≤ (2.7 : ℝ) ^ 3 by norm_num]
            exact (Real.log_le_iff_le_exp (by norm_num)).mpr he3
          nlinarith only [h1, h2, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 10),
            Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 12)]
        have hη_sq : η ^ 2 ≤ η := by nlinarith only [hη_pos, hη1]
        have hlog_sq : 1 / 4 ≤ (Real.log (2 / η)) ^ 2 := by
          nlinarith only [hlog_eta]
        calc 54 * η ^ 2 * 10 * Real.log 10 * Real.log (10 + 2)
            = 540 * η ^ 2 * (Real.log 10 * Real.log 12) := by norm_num; ring
          _ ≤ 540 * η * 9 := mul_le_mul (by linarith only [hη_sq]) hlog12 (by positivity) (by positivity)
          _ = 4860 * η := by ring
          _ ≤ 20000 * η * (1 / 4) := by linarith only [hη_pos]
          _ ≤ 20000 * η * (Real.log (2 / η)) ^ 2 := by
              exact mul_le_mul_of_nonneg_left hlog_sq (by positivity)
    have hsum1 := (Finset.sum_le_sum hterm).trans (by rw [← Finset.mul_sum])
    have hsum2 :
        (9 * η ^ 2 * Real.log (Y + 2)) *
            ∑ ρ ∈ sLo, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) ≤
          (9 * η ^ 2 * Real.log (Y + 2)) * (6 * Y * Real.log Y) :=
      mul_le_mul_of_nonneg_left (hcnt.trans hcnt2)
        (by have : 0 ≤ Real.log (Y + 2) := Real.log_nonneg (by linarith only [hY10]); positivity)
    exact (hsum1.trans hsum2).trans (by
      have heq : 9 * η ^ 2 * Real.log (Y + 2) * (6 * Y * Real.log Y) =
          54 * η ^ 2 * Y * Real.log Y * Real.log (Y + 2) := by ring
      rw [heq]; exact hprod_eta)
  have hHi_le :
      (∑ ρ ∈ sHi, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
          ‖(Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)‖ ^ 2 *
          Real.log (|ρ.im| + 2)) ≤
        4000000 * η * (Real.log (2 / η)) ^ 2 := by
    set sHiPos := sHi.filter (fun ρ ↦ 0 < ρ.im)
    set sHiNeg := sHi.filter (fun ρ ↦ ρ.im < 0)
    have hdisj : Disjoint sHiPos sHiNeg := Finset.disjoint_left.mpr fun ρ h1 h2 ↦
      not_lt.mpr (Finset.mem_filter.mp h1).2.le (Finset.mem_filter.mp h2).2
    have hunion : sHi = sHiPos ∪ sHiNeg := by
      ext ρ
      simp only [Finset.mem_union, sHiPos, sHiNeg, Finset.mem_filter]
      constructor
      · intro h
        have him := (hρ_re ρ (Finset.mem_filter.mp h).1).2.2
        rcases lt_or_gt_of_ne him with hn | hp
        · exact Or.inr ⟨h, hn⟩
        · exact Or.inl ⟨h, hp⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    set sHiAll := sHiPos ∪ (sHiNeg.image star)
    have hsHiAll : ∀ ρ ∈ sHiAll, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 ∧ Y < ρ.im := by
      intro ρ hρ
      rw [Finset.mem_union, Finset.mem_image] at hρ
      rcases hρ with h | ⟨ρ', hρ', rfl⟩
      · have hp := (Finset.mem_filter.mp h).2
        have hρ1 := Finset.mem_filter.mp (Finset.mem_filter.mp h).1
        refine ⟨hs ρ hρ1.1, ?_⟩
        rw [abs_of_pos hp] at hρ1; exact hρ1.2
      · have hn := (Finset.mem_filter.mp hρ').2
        have hρ1 := Finset.mem_filter.mp (Finset.mem_filter.mp hρ').1
        refine ⟨?_, ?_⟩
        · rw [show star ρ' = conj ρ' by rfl, ExplicitPrimeAbundancy.zetaEntireCompletion_conj,
            hs ρ' hρ1.1, map_zero]
        · have him : (conj ρ').im = -ρ'.im := by simp
          rw [show star ρ' = conj ρ' by rfl, him]
          rw [abs_of_neg hn] at hρ1
          exact hρ1.2
    have hbound_pos : ∀ sP : Finset ℂ,
        (∀ ρ ∈ sP, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 ∧ Y < ρ.im) →
        (∑ ρ ∈ sP, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
            (9 / ρ.im ^ 2) * Real.log (ρ.im + 2)) ≤
          2000000 * η * (Real.log (2 / η)) ^ 2 := by
      intro sP hsP
      set N₀ : ℕ := ⌊Y⌋₊
      have hN₀_10 : 10 ≤ N₀ := Nat.le_floor hY10
      set M_hi : ℕ := sP.sup (fun ρ ↦ ⌊ρ.im⌋₊) + 1
      have hcov : ∀ ρ ∈ sP, ⌊ρ.im⌋₊ ∈ Finset.Ico N₀ (N₀ + M_hi + 1) := fun ρ hρ ↦ by
        refine Finset.mem_Ico.mpr ⟨Nat.floor_mono (hsP ρ hρ).2.le, ?_⟩
        have hle := Finset.le_sup (f := fun ρ ↦ ⌊ρ.im⌋₊) hρ
        omega
      have hsum_strips :
          (∑ ρ ∈ sP, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
              (9 / ρ.im ^ 2) * Real.log (ρ.im + 2)) ≤
            ∑ n ∈ Finset.Ico N₀ (N₀ + M_hi + 1),
              ∑ ρ ∈ sP, if (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1 then
                (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
                  (9 / ρ.im ^ 2) * Real.log (ρ.im + 2)
              else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun ρ hρ ↦ ?_
        have hfl_nn : 0 ≤ ρ.im := (hY_pos.trans (hsP ρ hρ).2).le
        exact Finset.single_le_sum (f := fun n : ℕ ↦
          if (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1 then
            (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
              (9 / ρ.im ^ 2) * Real.log (ρ.im + 2) else 0)
          (fun n _ ↦ by
            split_ifs with h
            · have hnn : 0 ≤ Real.log (ρ.im + 2) := Real.log_nonneg (by linarith only [hfl_nn])
              positivity
            · exact le_rfl)
          (hcov ρ hρ) |>.trans' (by
            simp only [Nat.floor_le hfl_nn, Nat.lt_floor_add_one ρ.im, and_self, ↓reduceIte]
            exact le_rfl)
      have hstrip_le : ∀ n ∈ Finset.Ico N₀ (N₀ + M_hi + 1),
          (∑ ρ ∈ sP, if (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1 then
              (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
                (9 / ρ.im ^ 2) * Real.log (ρ.im + 2) else 0) ≤
            7200 * ((Real.log ((n : ℝ) + 3)) ^ 2 / ((n : ℝ) + 3) ^ 2) := by
        intro n hn
        have hn10 : 10 ≤ n := hN₀_10.trans (Finset.mem_Ico.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hterm : ∀ ρ ∈ sP,
            (if (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1 then
                (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
                  (9 / ρ.im ^ 2) * Real.log (ρ.im + 2) else 0) ≤
              (36 * Real.log ((n : ℝ) + 3) / ((n : ℝ) + 3) ^ 2) *
                (if ((n : ℤ) : ℝ) ≤ ρ.im ∧ ρ.im < ((n : ℤ) : ℝ) + 1 then
                  (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) else 0) := by
          intro ρ _
          split_ifs with h h'
          · have hsq_inv : 1 / ρ.im ^ 2 ≤ 4 / ((n : ℝ) + 3) ^ 2 := by
              have h1 : 1 / ρ.im ^ 2 ≤ 1 / (n : ℝ) ^ 2 :=
                one_div_le_one_div_of_le (sq_pos_of_pos hn_pos) (pow_le_pow_left₀ hn_pos.le h.1 2)
              have h2 : (n : ℝ) + 3 ≤ 2 * (n : ℝ) := by
                have : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
                linarith only [this]
              have h3 : 1 / (n : ℝ) ^ 2 ≤ 4 / ((n : ℝ) + 3) ^ 2 := by
                rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) (by positivity)]
                nlinarith only [h2]
              exact h1.trans h3
            have hlog_le : Real.log (ρ.im + 2) ≤ Real.log ((n : ℝ) + 3) :=
              Real.log_le_log (by linarith only [hn_pos, h.1]) (by linarith only [h.2])
            have hlog_nn : 0 ≤ Real.log (ρ.im + 2) := Real.log_nonneg (by linarith only [hn_pos, h.1])
            have hprod : (9 / ρ.im ^ 2) * Real.log (ρ.im + 2) ≤
                (36 / ((n : ℝ) + 3) ^ 2) * Real.log ((n : ℝ) + 3) := by
              have h9 : 9 / ρ.im ^ 2 ≤ 36 / ((n : ℝ) + 3) ^ 2 := by
                nlinarith only [hsq_inv,
                  show 9 * (1 / ρ.im ^ 2) = 9 / ρ.im ^ 2 by ring,
                  show 9 * (4 / ((n : ℝ) + 3) ^ 2) = 36 / ((n : ℝ) + 3) ^ 2 by ring]
              exact mul_le_mul h9 hlog_le hlog_nn (by positivity)
            have hfin := mul_le_mul_of_nonneg_left hprod
              (Nat.cast_nonneg (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ))
            linarith only [hfin,
              show (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
                  ((36 / ((n : ℝ) + 3) ^ 2) * Real.log ((n : ℝ) + 3)) =
                (36 * Real.log ((n : ℝ) + 3) / ((n : ℝ) + 3) ^ 2) *
                  (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) by ring]
          · exfalso; apply h'; push_cast; exact h
          · have : 0 ≤ Real.log ((n : ℝ) + 3) := Real.log_nonneg (by linarith only [hn_pos])
            positivity
          · rw [mul_zero]
        have hsum1 :
            (∑ ρ ∈ sP, if (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1 then
                (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
                  (9 / ρ.im ^ 2) * Real.log (ρ.im + 2) else 0) ≤
              (36 * Real.log ((n : ℝ) + 3) / ((n : ℝ) + 3) ^ 2) *
                ∑ ρ ∈ sP, if ((n : ℤ) : ℝ) ≤ ρ.im ∧ ρ.im < ((n : ℤ) : ℝ) + 1 then
                  (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) else 0 :=
          (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
        have huc := unit_interval_zero_count_le (n : ℤ) sP (fun ρ hρ ↦ (hsP ρ hρ).1)
        have huc' : ∑ ρ ∈ sP, (if ((n : ℤ) : ℝ) ≤ ρ.im ∧ ρ.im < ((n : ℤ) : ℝ) + 1 then
            (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) else 0) ≤
            200 * Real.log ((n : ℝ) + 3) := by
          have habs : |((n : ℤ) : ℝ)| = (n : ℝ) := by push_cast; exact abs_of_nonneg hn_pos.le
          rwa [← habs]
        have hlog3_nn : 0 ≤ Real.log ((n : ℝ) + 3) := Real.log_nonneg (by linarith only [hn_pos])
        have hfac_nn : 0 ≤ 36 * Real.log ((n : ℝ) + 3) / ((n : ℝ) + 3) ^ 2 := by positivity
        have hmul2 := mul_le_mul_of_nonneg_left huc' hfac_nn
        linarith only [hsum1, hmul2,
          show (36 * Real.log ((n : ℝ) + 3) / ((n : ℝ) + 3) ^ 2) * (200 * Real.log ((n : ℝ) + 3)) =
            7200 * ((Real.log ((n : ℝ) + 3)) ^ 2 / ((n : ℝ) + 3) ^ 2) by ring]
      have htele :
          ∑ n ∈ Finset.Ico N₀ (N₀ + M_hi + 1),
              7200 * ((Real.log ((n : ℝ) + 3)) ^ 2 / ((n : ℝ) + 3) ^ 2) ≤
            7200 * (((Real.log ((N₀ : ℝ) + 2)) ^ 2 + 2 * Real.log ((N₀ : ℝ) + 2) + 2) / ((N₀ : ℝ) + 2)) := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        set h : ℝ → ℝ := fun u ↦ ((Real.log u) ^ 2 + 2 * Real.log u + 2) / u
        have hrew_ico :
            (∑ n ∈ Finset.Ico N₀ (N₀ + M_hi + 1),
                (Real.log ((n : ℝ) + 3)) ^ 2 / ((n : ℝ) + 3) ^ 2) =
              ∑ j ∈ Finset.range (M_hi + 1),
                (Real.log (((N₀ + j : ℕ) : ℝ) + 3)) ^ 2 / (((N₀ + j : ℕ) : ℝ) + 3) ^ 2 := by
          rw [Nat.add_assoc N₀ M_hi 1, Finset.sum_Ico_eq_sum_range]
          simp only [Nat.add_sub_cancel_left]
        rw [hrew_ico]
        have hstep_j : ∀ j ∈ Finset.range (M_hi + 1),
            (Real.log (((N₀ + j : ℕ) : ℝ) + 3)) ^ 2 / (((N₀ + j : ℕ) : ℝ) + 3) ^ 2 ≤
              (-h (((N₀ + (j + 1) : ℕ) : ℝ) + 2)) - (-h (((N₀ + j : ℕ) : ℝ) + 2)) := fun j _ ↦ by
          have hs := log_sq_div_sq_tail_step (N₀ + j) (by omega)
          have heq : (((N₀ + (j + 1) : ℕ) : ℝ) + 2) = (((N₀ + j : ℕ) : ℝ) + 3) := by
            push_cast; ring
          rw [heq]
          linarith only [hs]
        have hsum_r := Finset.sum_le_sum hstep_j
        rw [Finset.sum_range_sub (fun j ↦ -h (((N₀ + j : ℕ) : ℝ) + 2)) (M_hi + 1)] at hsum_r
        simp only [Nat.add_zero, sub_neg_eq_add] at hsum_r
        have hnonpos : -h (((N₀ + (M_hi + 1) : ℕ) : ℝ) + 2) ≤ 0 := by
          dsimp only [h]
          have hlog_nn : 0 ≤ Real.log (((N₀ + (M_hi + 1) : ℕ) : ℝ) + 2) :=
            Real.log_nonneg (by linarith only [(Nat.cast_nonneg (N₀ + (M_hi + 1)) : (0 : ℝ) ≤ _)])
          exact neg_nonpos.mpr (div_nonneg
            (by linarith only [hlog_nn, sq_nonneg (Real.log (((N₀ + (M_hi + 1) : ℕ) : ℝ) + 2))])
            (by positivity))
        linarith only [hsum_r, hnonpos]
      have hN₀_ub :
          7200 * (((Real.log ((N₀ : ℝ) + 2)) ^ 2 + 2 * Real.log ((N₀ : ℝ) + 2) + 2) / ((N₀ : ℝ) + 2)) ≤
            2000000 * η * (Real.log (2 / η)) ^ 2 := by
        have hN₀_geY : Y ≤ (N₀ : ℝ) + 2 := by linarith only [Nat.lt_floor_add_one Y]
        have hN₀_le2Y : (N₀ : ℝ) + 2 ≤ 2 * Y := by
          have h1 : (N₀ : ℝ) ≤ Y := Nat.floor_le hY_pos.le
          linarith only [h1, hY10]
        have hlog_Y : Real.log ((N₀ : ℝ) + 2) ≤ Real.log (2 * Y) :=
          Real.log_le_log (by positivity) hN₀_le2Y
        have hlog2Y_ge2 : 2 ≤ Real.log (2 * Y) := by
          have he2 : Real.exp 2 ≤ 2 * Y := by
            have h8 : Real.exp 2 < 8 := by
              have he : Real.exp 1 < 2.72 := by linarith only [Real.exp_one_lt_d9]
              rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
              nlinarith only [he, Real.exp_pos 1]
            linarith only [h8, hY10]
          exact (Real.le_log_iff_exp_le (by positivity)).mpr he2
        have hnum_le : (Real.log ((N₀ : ℝ) + 2)) ^ 2 + 2 * Real.log ((N₀ : ℝ) + 2) + 2 ≤
            (5 / 2 : ℝ) * (Real.log (2 * Y)) ^ 2 := by
          have hsq : (Real.log ((N₀ : ℝ) + 2)) ^ 2 ≤ (Real.log (2 * Y)) ^ 2 :=
            pow_le_pow_left₀ (Real.log_nonneg (by linarith only [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ _)])) hlog_Y 2
          nlinarith only [hsq, hlog_Y, hlog2Y_ge2]
        have hY_eta_prod : (Real.log (2 * Y)) ^ 2 / Y ≤ 100 * η * (Real.log (2 / η)) ^ 2 := by
          by_cases hη10 : η ≤ 1 / 10
          · have hY_eq : Y = 1 / η := max_eq_right (by rw [le_div_iff₀ hη_pos]; linarith only [hη10])
            rw [hY_eq]
            have h2Y : 2 * (1 / η) = 2 / η := by ring
            rw [h2Y, div_div_eq_mul_div, div_one]
            nlinarith only [sq_nonneg (Real.log (2 / η)), hη_pos]
          · push Not at hη10
            have hY_eq : Y = 10 := max_eq_left (by rw [div_le_iff₀ hη_pos]; linarith only [hη10])
            rw [hY_eq]
            have hlog20 : Real.log (2 * 10) ≤ 4 := by
              have he4 : (2 * 10 : ℝ) ≤ Real.exp 4 := by
                have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
                have h2 : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
                have h3 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
                linarith only [h2, h3, show (20 : ℝ) ≤ (2.7 : ℝ) ^ 4 by norm_num]
              exact (Real.log_le_iff_le_exp (by norm_num)).mpr he4
            have hlog2 : 1 / 2 ≤ Real.log (2 / η) := by
              have h1 : 1 / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
              exact h1.trans (Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hη_pos]; linarith only [hη1]))
            have hsq20 : (Real.log (2 * 10)) ^ 2 / 10 ≤ 16 / 10 := by
              have h1 : (Real.log (2 * 10)) ^ 2 ≤ 16 := by
                have : 0 ≤ Real.log (2 * 10) := Real.log_nonneg (by norm_num)
                nlinarith only [this, hlog20]
              exact div_le_div_of_nonneg_right h1 (by norm_num)
            have h100η : 16 / 10 ≤ 100 * η * (Real.log (2 / η)) ^ 2 := by
              have hη4 : (100 * η) * (Real.log (2 / η)) ^ 2 ≥ (100 * (1 / 10)) * (1 / 4) := by
                have h1 : 1 / 4 ≤ (Real.log (2 / η)) ^ 2 := by nlinarith only [hlog2]
                have h2 : 10 ≤ 100 * η := by linarith only [hη10]
                nlinarith only [h1, h2]
              linarith only [hη4]
            exact hsq20.trans h100η
        have hdiv_all :
            ((Real.log ((N₀ : ℝ) + 2)) ^ 2 + 2 * Real.log ((N₀ : ℝ) + 2) + 2) / ((N₀ : ℝ) + 2) ≤
              (5 / 2 : ℝ) * ((Real.log (2 * Y)) ^ 2 / Y) := by
          calc ((Real.log ((N₀ : ℝ) + 2)) ^ 2 + 2 * Real.log ((N₀ : ℝ) + 2) + 2) / ((N₀ : ℝ) + 2)
              ≤ ((5 / 2 : ℝ) * (Real.log (2 * Y)) ^ 2) / Y :=
                div_le_div₀ (by positivity) hnum_le hY_pos hN₀_geY
            _ = (5 / 2 : ℝ) * ((Real.log (2 * Y)) ^ 2 / Y) := by ring
        calc 7200 * (((Real.log ((N₀ : ℝ) + 2)) ^ 2 + 2 * Real.log ((N₀ : ℝ) + 2) + 2) / ((N₀ : ℝ) + 2))
            ≤ 7200 * ((5 / 2 : ℝ) * (100 * η * (Real.log (2 / η)) ^ 2)) :=
              mul_le_mul_of_nonneg_left (hdiv_all.trans (mul_le_mul_of_nonneg_left hY_eta_prod (by norm_num)))
                (by norm_num)
          _ = 1800000 * η * (Real.log (2 / η)) ^ 2 := by ring
          _ ≤ 2000000 * η * (Real.log (2 / η)) ^ 2 := by gcongr; norm_num
      exact (hsum_strips.trans (Finset.sum_le_sum hstrip_le)).trans (htele.trans hN₀_ub)
    have hpos_part :
        (∑ ρ ∈ sHiPos, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
            ‖(Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)‖ ^ 2 *
            Real.log (|ρ.im| + 2)) ≤ 2000000 * η * (Real.log (2 / η)) ^ 2 := by
      have hle : ∑ ρ ∈ sHiPos, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
            ‖(Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)‖ ^ 2 *
            Real.log (|ρ.im| + 2) ≤
          ∑ ρ ∈ sHiPos, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
            (9 / ρ.im ^ 2) * Real.log (ρ.im + 2) := by
        refine Finset.sum_le_sum fun ρ hρ ↦ ?_
        have hp := (Finset.mem_filter.mp hρ).2
        have hρs := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).1
        rw [abs_of_pos hp]
        have h1 : ‖(Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)‖ ^ 2 ≤
            (3 / ρ.im) ^ 2 := by
          simpa only [abs_of_pos hp] using pow_le_pow_left₀ (norm_nonneg _) (ha_hi ρ hρs) 2
        have h2 : (3 / ρ.im) ^ 2 = 9 / ρ.im ^ 2 := by ring
        have h3 : 0 ≤ Real.log (ρ.im + 2) := Real.log_nonneg (by linarith only [hp])
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (h1.trans_eq h2) (Nat.cast_nonneg _)) h3
      exact hle.trans (hbound_pos sHiPos (fun ρ hρ ↦ hsHiAll ρ (Finset.mem_union_left _ hρ)))
    have hneg_part :
        (∑ ρ ∈ sHiNeg, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
            ‖(Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)‖ ^ 2 *
            Real.log (|ρ.im| + 2)) ≤ 2000000 * η * (Real.log (2 / η)) ^ 2 := by
      have hle : ∑ ρ ∈ sHiNeg, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
            ‖(Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)‖ ^ 2 *
            Real.log (|ρ.im| + 2) ≤
          ∑ ρ ∈ sHiNeg.image star, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
            (9 / ρ.im ^ 2) * Real.log (ρ.im + 2) := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ star_injective hab)]
        refine Finset.sum_le_sum fun ρ hρ ↦ ?_
        have hn := (Finset.mem_filter.mp hρ).2
        have hρs := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).1
        have hconj_ord : analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion (star ρ) =
            analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ :=
          ExplicitPrimeAbundancy.analyticOrderNatAt_zetaEntireCompletion_conj_aux ρ
        have him_star : (star ρ).im = -ρ.im := by simp
        rw [hconj_ord, him_star]
        have h1 : ‖(Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)‖ ^ 2 ≤
            (3 / (-ρ.im)) ^ 2 := by
          simpa only [abs_of_neg hn] using pow_le_pow_left₀ (norm_nonneg _) (ha_hi ρ hρs) 2
        have h2 : (3 / (-ρ.im)) ^ 2 = 9 / (-ρ.im) ^ 2 := by ring
        rw [abs_of_neg hn]
        have h3 : 0 ≤ Real.log (-ρ.im + 2) := Real.log_nonneg (by linarith only [hn])
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (h1.trans_eq h2) (Nat.cast_nonneg _)) h3
      exact hle.trans (hbound_pos (sHiNeg.image star)
        (fun ρ hρ ↦ hsHiAll ρ (Finset.mem_union_right _ hρ)))
    rw [hunion, Finset.sum_union hdisj]
    linarith only [hpos_part, hneg_part]
  have hnn : 0 ≤ η * (Real.log (2 / η)) ^ 2 := mul_nonneg hη_pos.le (sq_nonneg _)
  have hsum_bd :
      ∑ ρ ∈ s, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
          ‖(Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)‖ ^ 2 *
          Real.log (|ρ.im| + 2) ≤
        4020000 * (η * (Real.log (2 / η)) ^ 2) := by
    linarith only [hsplit, hLo_le, hHi_le]
  calc _ ≤ 4020000 * (η * (Real.log (2 / η)) ^ 2) := hsum_bd
    _ ≤ 5000000 * (η * (Real.log (2 / η)) ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) hnn
    _ = 5000000 * η * (Real.log (2 / η)) ^ 2 := by ring

private lemma integrableOn_hannDiffSq {X L η : ℝ} (hX : 4 ≤ X) (hL : 0 < L) (hη : 0 < η)
    (hf : ∫⁻ x in Set.Icc X (2 * X),
        ENNReal.ofReal (((hannPsi L (x * Real.exp η) - hannPsi L x) -
          (x * Real.exp η - x) * (ExplicitPrimeAbundancy.hannLaplace L 1).re) ^ 2) < ⊤) :
    IntegrableOn
      (fun x : ℝ ↦
        ((hannPsi L (x * Real.exp η) - hannPsi L x) -
          (x * Real.exp η - x) * (ExplicitPrimeAbundancy.hannLaplace L 1).re) ^ 2)
      (Set.Icc X (2 * X)) volume := by
  set ψL : ℝ → ℝ := fun t ↦ hannPsi L (max t 1)
  have hψL_mono : Monotone ψL := fun t₁ t₂ ht ↦
    hannPsi_mono hL (by rw [Set.mem_Ioi]; exact lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (by rw [Set.mem_Ioi]; exact lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (max_le_max ht le_rfl)
  have hψL_meas : Measurable ψL := hψL_mono.measurable
  set G : ℝ → ℝ := fun x ↦
    ((ψL (x * Real.exp η) - ψL x) -
      (x * Real.exp η - x) * (ExplicitPrimeAbundancy.hannLaplace L 1).re) ^ 2
  have hG_meas : Measurable G :=
    (((hψL_meas.comp (continuous_id.mul continuous_const).measurable).sub hψL_meas).sub
      (((continuous_id.mul continuous_const).sub continuous_id).mul continuous_const).measurable).pow_const 2
  have hG_eq : Set.EqOn G
      (fun x : ℝ ↦
        ((hannPsi L (x * Real.exp η) - hannPsi L x) -
          (x * Real.exp η - x) * (ExplicitPrimeAbundancy.hannLaplace L 1).re) ^ 2)
      (Set.Icc X (2 * X)) := by
    intro x hx
    have hx1 : 1 ≤ x := by linarith only [hX, hx.1]
    have hxη1 : 1 ≤ x * Real.exp η := one_le_mul_of_one_le_of_one_le hx1 (Real.one_le_exp hη.le)
    simp only [G, ψL, max_eq_left hx1, max_eq_left hxη1]
  have hae_meas : AEStronglyMeasurable
      (fun x : ℝ ↦
        ((hannPsi L (x * Real.exp η) - hannPsi L x) -
          (x * Real.exp η - x) * (ExplicitPrimeAbundancy.hannLaplace L 1).re) ^ 2)
      (volume.restrict (Set.Icc X (2 * X))) :=
    hG_meas.aestronglyMeasurable.congr ((ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall hG_eq))
  refine ⟨hae_meas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
  exact hf

private lemma image_exp_Icc_log {X : ℝ} (hX : 0 < X) :
    Real.exp '' Set.Icc (Real.log X) (Real.log X + Real.log 2) = Set.Icc X (2 * X) := by
  ext y
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← Real.exp_log hX]; exact Real.exp_le_exp.mpr hu1
    · rw [← Real.log_mul hX.ne' two_ne_zero] at hu2
      have hle : Real.exp (Real.log (2 * X)) = 2 * X := Real.exp_log (by positivity)
      calc Real.exp u ≤ Real.exp (Real.log (X * 2)) := Real.exp_le_exp.mpr hu2
        _ = 2 * X := by rw [mul_comm, Real.exp_log (by positivity)]
  · intro ⟨hy1, hy2⟩
    have hy_pos : 0 < y := hX.trans_le hy1
    refine ⟨Real.log y, ⟨Real.log_le_log hX hy1, ?_⟩, Real.exp_log hy_pos⟩
    rw [← Real.log_mul hX.ne' two_ne_zero, mul_comm X 2]
    exact Real.log_le_log hy_pos hy2

private lemma eta_mul_log_sq_le_eight {η : ℝ} (hη_pos : 0 < η) (hη1 : η ≤ 1) :
    η * (Real.log (2 / η)) ^ 2 ≤ 8 := by
  set u : ℝ := 2 / η
  have hu2 : 2 ≤ u := by rw [le_div_iff₀ hη_pos]; linarith only [hη1]
  have hu_pos : 0 < u := by positivity
  have hlog_le : Real.log u ≤ 2 * Real.sqrt u := by
    have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have h1 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
    have hlog2 : Real.log u = 2 * Real.log (Real.sqrt u) := by
      calc Real.log u = Real.log (Real.sqrt u ^ 2) := by rw [hsq]
        _ = 2 * Real.log (Real.sqrt u) := by rw [Real.log_pow, Nat.cast_ofNat]
    linarith only [h1, hlog2]
  have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg (by linarith only [hu2])
  have hsq_le : (Real.log u) ^ 2 ≤ 4 * u := by
    calc (Real.log u) ^ 2 ≤ (2 * Real.sqrt u) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
      _ = 4 * (Real.sqrt u ^ 2) := by ring
      _ = 4 * u := by rw [Real.sq_sqrt hu_pos.le]
  dsimp only [u] at hsq_le
  have h1 : η * (Real.log (2 / η)) ^ 2 ≤ η * (4 * (2 / η)) :=
    mul_le_mul_of_nonneg_left hsq_le hη_pos.le
  linarith only [h1, show η * (4 * (2 / η)) = 8 by field_simp [hη_pos.ne']; norm_num]

private lemma leftLine_sq_div_exp_le {X L η x : ℝ} (hX : 4 ≤ X) (hL : 0 < L) (hL1 : L ≤ 1)
    (hη_pos : 0 < η) (hη1 : η ≤ 1) (hXη : 1 / (10 * X) ≤ η) (hLη : η / 20 ≤ L)
    (hx_lo : X ≤ x) :
    (hannLeftLineBoundSharp L x + hannLeftLineBoundSharp L (x * Real.exp η)) ^ 2 / x ≤
      10000000000 * η * (Real.log (2 / η)) ^ 2 := by
  have hx_pos : 0 < x := by linarith only [hX, hx_lo]
  have hxη_ge : x ≤ x * Real.exp η := le_mul_of_one_le_right hx_pos.le (Real.one_le_exp hη_pos.le)
  have h4pi_ge1 : 1 ≤ 4 * π / L := by
    rw [one_le_div hL]
    linarith only [Real.pi_gt_three, hL1]
  have h4pi_log_nn : 0 ≤ Real.log (4 * π / L) := Real.log_nonneg h4pi_ge1
  have h4pi2_log_nn : 0 ≤ Real.log (4 * π / L + 2) :=
    Real.log_nonneg (by linarith only [h4pi_ge1])
  have h4pi_le : 4 * π / L + 2 ≤ 302 / η := by
    have hpi : 4 * π ≤ 13 := by linarith only [Real.pi_lt_d4]
    have hdiv : 4 * π / L ≤ 260 / η := by
      calc 4 * π / L ≤ 13 / (η / 20) := div_le_div₀ (by positivity) hpi (by positivity) hLη
        _ = 260 / η := by ring
    have h2 : (2 : ℝ) ≤ 42 / η := by rw [le_div_iff₀ hη_pos]; linarith only [hη1]
    linarith only [hdiv, h2, show 260 / η + 42 / η = 302 / η by ring]
  have hlog2_half : 1 / 2 ≤ Real.log (2 / η) := by
    have h1 : 1 / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    exact h1.trans (Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hη_pos]; linarith only [hη1]))
  have hlog_302 : Real.log (4 * π / L + 2) ≤ 14 * Real.log (2 / η) := by
    have h1 : Real.log (4 * π / L + 2) ≤ Real.log (302 / η) :=
      Real.log_le_log (by positivity) h4pi_le
    have h2 : Real.log (302 / η) = Real.log 151 + Real.log (2 / η) := by
      rw [show (302 / η : ℝ) = 151 * (2 / η) by ring, Real.log_mul (by norm_num) (by positivity)]
    have h151 : Real.log 151 ≤ 6 := by
      have he6 : (151 : ℝ) ≤ Real.exp 6 := by
        have h1' : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have h2' : (2.7 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h1' 6
        have h3' : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
        linarith only [h2', h3', show (151 : ℝ) ≤ (2.7 : ℝ) ^ 6 by norm_num]
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr he6
    linarith only [h1, h2, h151, hlog2_half]
  have hlog_4pi : Real.log (4 * π / L) ≤ 14 * Real.log (2 / η) :=
    (Real.log_le_log (by positivity) (by norm_num)).trans hlog_302
  have hfac_ub : ∀ y : ℝ, x ≤ y →
      0 ≤ hannLeftLineBoundSharp L y ∧
      hannLeftLineBoundSharp L y ≤ x ^ (-(1 / 2 : ℝ)) * (1500 * (Real.log (2 / η)) ^ 2) := by
    intro y hy
    rw [hannLeftLineBoundSharp_eq]
    have hy_pos : 0 < y := hx_pos.trans_le hy
    have hbr_nn : 0 ≤ 40 + (Real.log (4 * π / L + 2) + 28) * (Real.log (4 * π / L) + 1) := by
      have h1 : 0 ≤ Real.log (4 * π / L + 2) + 28 := by linarith only [h4pi2_log_nn]
      have h2 : 0 ≤ Real.log (4 * π / L) + 1 := by linarith only [h4pi_log_nn]
      positivity
    refine ⟨mul_nonneg (Real.rpow_nonneg hy_pos.le _) hbr_nn, ?_⟩
    have hy_rpow : y ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hy_pos.le, Real.rpow_neg hx_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos _) (Real.rpow_le_rpow hx_pos.le hy (by norm_num))
    have h1 : Real.log (4 * π / L + 2) + 28 ≤ 70 * Real.log (2 / η) := by
      linarith only [hlog_302, hlog2_half]
    have h2 : Real.log (4 * π / L) + 1 ≤ 16 * Real.log (2 / η) := by
      linarith only [hlog_4pi, hlog2_half]
    have h3 : (Real.log (4 * π / L + 2) + 28) * (Real.log (4 * π / L) + 1) ≤
        1120 * (Real.log (2 / η)) ^ 2 := by
      calc (Real.log (4 * π / L + 2) + 28) * (Real.log (4 * π / L) + 1)
          ≤ (70 * Real.log (2 / η)) * (16 * Real.log (2 / η)) :=
            mul_le_mul h1 h2 (by linarith only [h4pi_log_nn]) (by positivity)
        _ = 1120 * (Real.log (2 / η)) ^ 2 := by ring
    have h40 : (40 : ℝ) ≤ 160 * (Real.log (2 / η)) ^ 2 := by nlinarith only [hlog2_half]
    have hbr : 40 + (Real.log (4 * π / L + 2) + 28) * (Real.log (4 * π / L) + 1) ≤
        1500 * (Real.log (2 / η)) ^ 2 := by linarith only [h3, h40]
    exact mul_le_mul hy_rpow hbr hbr_nn (by positivity)
  obtain ⟨hnn1, hub1⟩ := hfac_ub x le_rfl
  obtain ⟨hnn2, hub2⟩ := hfac_ub (x * Real.exp η) hxη_ge
  have hsum_nn : 0 ≤ hannLeftLineBoundSharp L x + hannLeftLineBoundSharp L (x * Real.exp η) :=
    add_nonneg hnn1 hnn2
  have hsum_ub :
      hannLeftLineBoundSharp L x + hannLeftLineBoundSharp L (x * Real.exp η) ≤
        x ^ (-(1 / 2 : ℝ)) * (3000 * (Real.log (2 / η)) ^ 2) := by
    linarith only [hub1, hub2]
  have hsq_x : (x ^ (-(1 / 2 : ℝ))) ^ 2 = x⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
    norm_num
    exact Real.rpow_neg_one x
  have hsq_le :
      (hannLeftLineBoundSharp L x + hannLeftLineBoundSharp L (x * Real.exp η)) ^ 2 / x ≤
        9000000 / x ^ 2 * (Real.log (2 / η)) ^ 4 := by
    have h1 := pow_le_pow_left₀ hsum_nn hsum_ub 2
    have h2 : (x ^ (-(1 / 2 : ℝ)) * (3000 * (Real.log (2 / η)) ^ 2)) ^ 2 =
        x⁻¹ * 9000000 * (Real.log (2 / η)) ^ 4 := by
      calc (x ^ (-(1 / 2 : ℝ)) * (3000 * (Real.log (2 / η)) ^ 2)) ^ 2
          = (x ^ (-(1 / 2 : ℝ))) ^ 2 * 9000000 * (Real.log (2 / η)) ^ 4 := by ring
        _ = x⁻¹ * 9000000 * (Real.log (2 / η)) ^ 4 := by rw [hsq_x]
    calc (hannLeftLineBoundSharp L x + hannLeftLineBoundSharp L (x * Real.exp η)) ^ 2 / x
        ≤ (x⁻¹ * 9000000 * (Real.log (2 / η)) ^ 4) / x :=
          div_le_div_of_nonneg_right (h1.trans_eq h2) hx_pos.le
      _ = 9000000 / x ^ 2 * (Real.log (2 / η)) ^ 4 := by
          field_simp [hx_pos.ne']
  have hinv_le : 1 / x ^ 2 ≤ 100 * η ^ 2 := by
    have hinv1 : 1 / x ≤ 10 * η := by
      have h1 : 1 / x ≤ 1 / X := one_div_le_one_div_of_le (by linarith only [hX]) hx_lo
      have h2 : 1 / X ≤ 10 * η := by
        have := mul_le_mul_of_nonneg_left hXη (by norm_num : (0 : ℝ) ≤ 10)
        linarith only [this, show 10 * (1 / (10 * X)) = 1 / X by field_simp [(by linarith only [hX] : X ≠ 0)]]
      exact h1.trans h2
    calc 1 / x ^ 2 = (1 / x) ^ 2 := by ring
      _ ≤ (10 * η) ^ 2 := pow_le_pow_left₀ (by positivity) hinv1 2
      _ = 100 * η ^ 2 := by ring
  have h9m : 9000000 / x ^ 2 * (Real.log (2 / η)) ^ 4 ≤
      9000000 * (100 * η ^ 2) * (Real.log (2 / η)) ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_left hinv_le (by positivity : (0 : ℝ) ≤ 9000000)
    have hmul2 := mul_le_mul_of_nonneg_right hmul (pow_nonneg (by linarith only [hlog2_half]) 4)
    linarith only [hmul2,
      show 9000000 * (1 / x ^ 2) * (Real.log (2 / η)) ^ 4 =
        9000000 / x ^ 2 * (Real.log (2 / η)) ^ 4 by ring]
  have heta_pow : 9000000 * (100 * η ^ 2) * (Real.log (2 / η)) ^ 4 ≤
      7200000000 * η * (Real.log (2 / η)) ^ 2 := by
    have hmul := eta_mul_log_sq_le_eight hη_pos hη1
    calc 9000000 * (100 * η ^ 2) * (Real.log (2 / η)) ^ 4
        = 900000000 * (η * (Real.log (2 / η)) ^ 2) * (η * (Real.log (2 / η)) ^ 2) := by ring
      _ ≤ 900000000 * 8 * (η * (Real.log (2 / η)) ^ 2) := by
          gcongr
      _ = 7200000000 * η * (Real.log (2 / η)) ^ 2 := by ring
  have hlog_sq_nn : 0 ≤ (Real.log (2 / η)) ^ 2 := sq_nonneg _
  linarith only [hsq_le, h9m, heta_pow,
    show 7200000000 * η * (Real.log (2 / η)) ^ 2 ≤ 10000000000 * η * (Real.log (2 / η)) ^ 2 by
      gcongr; norm_num]

private lemma norm_sq_zdiff_div_exp_eq_trigPoly (hRH : RiemannHypothesis) {L η T u : ℝ} :
    ‖∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip T).toFinset,
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
          ((((Real.exp u * Real.exp η : ℝ) : ℂ) ^ ρ - ((Real.exp u : ℝ) : ℂ) ^ ρ) *
            (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ))‖ ^ 2 / Real.exp u =
      ‖∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip T).toFinset,
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
          ((Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)) *
          Complex.exp (I * (ρ.im : ℂ) * (u : ℂ))‖ ^ 2 := by
  set hfinT := ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip T
  set s := hfinT.toFinset
  set c_u : ℂ := Complex.exp ((u / 2 : ℝ) : ℂ)
  have hsum_eq :
      (∑ ρ ∈ s, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
          ((((Real.exp u * Real.exp η : ℝ) : ℂ) ^ ρ - ((Real.exp u : ℝ) : ℂ) ^ ρ) *
            (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ))) =
        c_u * ∑ ρ ∈ s, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
          ((Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)) *
          Complex.exp (I * (ρ.im : ℂ) * (u : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    have hξ0 := (hfinT.mem_toFinset.mp hρ).1
    obtain ⟨hre0, hre1, hζ0⟩ := ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero hξ0
    have hnt : ¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, rfl⟩
      have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      linarith only [hre0, hre]
    have hne1 : ρ ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hre1; exact lt_irrefl 1 hre1
    have hhalf := hRH ρ hζ0 hnt hne1
    have hcp1 : ((Real.exp u : ℝ) : ℂ) ^ ρ = Complex.exp (ρ * (u : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos u).ne'),
        ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, mul_comm]
    have hcp2 : ((Real.exp u * Real.exp η : ℝ) : ℂ) ^ ρ =
        Complex.exp (ρ * (u : ℂ)) * Complex.exp (ρ * (η : ℂ)) := by
      rw [← Real.exp_add u η, Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos (u + η)).ne'),
        ← Complex.ofReal_log (Real.exp_pos (u + η)).le, Real.log_exp, mul_comm]
      push_cast
      rw [mul_add, Complex.exp_add]
    have hfac : Complex.exp (ρ * (u : ℂ)) = c_u * Complex.exp (I * (ρ.im : ℂ) * (u : ℂ)) := by
      have hρ : ρ = ((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I := by
        simpa only [hhalf] using (Complex.re_add_im ρ).symm
      calc Complex.exp (ρ * (u : ℂ))
          = Complex.exp ((((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I) * (u : ℂ)) := by rw [← hρ]
        _ = Complex.exp (((u / 2 : ℝ) : ℂ) + I * (ρ.im : ℂ) * (u : ℂ)) := by
            congr 1; push_cast; ring
        _ = c_u * Complex.exp (I * (ρ.im : ℂ) * (u : ℂ)) := by
            rw [Complex.exp_add]
    rw [hcp1, hcp2, hfac]
    ring
  have hnorm_cu : ‖c_u‖ ^ 2 = Real.exp u := by
    dsimp only [c_u]
    rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      sq, ← Real.exp_add]
    congr 1
    ring
  rw [hsum_eq, norm_mul, mul_pow, hnorm_cu,
    mul_div_cancel_left₀ _ (Real.exp_pos u).ne']

private lemma trigPoly_l2_bound (hRH : RiemannHypothesis) {L η T X C_strip : ℝ}
    (hL : 0 < L) (hη_pos : 0 < η) (hη1 : η ≤ 1) (hT : 1 ≤ T)
    (hC_strip : ∀ t₀ : ℝ,
      ∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip T).toFinset,
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
          (1 + (t₀ - ρ.im) ^ 2) ≤ C_strip * Real.log (|t₀| + 2)) :
    ∫ u in (Real.log X)..(Real.log X + Real.log 2),
        ‖∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip T).toFinset,
            (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
              ((Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)) *
              Complex.exp (I * (ρ.im : ℂ) * (u : ℂ))‖ ^ 2 ≤
      200000000 * C_strip * η * (Real.log (2 / η)) ^ 2 := by
  set s := (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip T).toFinset
  set w : ℂ → ℝ := fun ρ ↦ (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ)
  set a : ℂ → ℂ := fun ρ ↦ (Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)
  set γ : ℂ → ℝ := fun ρ ↦ ρ.im
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_half : 1 / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr he
  have hAB : Real.log X < Real.log X + Real.log 2 := by linarith only [hlog2_pos]
  have hfejer := fejer_integral_bound s w (fun _ _ ↦ Nat.cast_nonneg _) a γ hAB
  have hdiff_eq : (Real.log X + Real.log 2) - Real.log X = Real.log 2 := by ring
  rw [hdiff_eq] at hfejer
  have hinner : ∀ ρ ∈ s,
      (∑ ρ' ∈ s, w ρ' / (1 + (Real.log 2 * (γ ρ - γ ρ')) ^ 2)) ≤
        4 * C_strip * Real.log (|ρ.im| + 2) := fun ρ _ ↦ by
    have hle1 : (∑ ρ' ∈ s, w ρ' / (1 + (Real.log 2 * (γ ρ - γ ρ')) ^ 2)) ≤
        ∑ ρ' ∈ s, 4 * (w ρ' / (1 + (ρ.im - ρ'.im) ^ 2)) := by
      refine Finset.sum_le_sum fun ρ' _ ↦ ?_
      have hden : 1 + (γ ρ - γ ρ') ^ 2 ≤ 4 * (1 + (Real.log 2 * (γ ρ - γ ρ')) ^ 2) := by
        have h4 : 1 ≤ 4 * (Real.log 2) ^ 2 := by nlinarith only [hlog2_half]
        have hsq := sq_nonneg (γ ρ - γ ρ')
        have hm := mul_le_mul_of_nonneg_right h4 hsq
        linarith only [hm,
          show 4 * (Real.log 2) ^ 2 * (γ ρ - γ ρ') ^ 2 =
            4 * (Real.log 2 * (γ ρ - γ ρ')) ^ 2 by ring]
      have hdiv : 1 / (1 + (Real.log 2 * (γ ρ - γ ρ')) ^ 2) ≤ 4 / (1 + (ρ.im - ρ'.im) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        simpa only [one_mul, γ] using hden
      have hw_nn : 0 ≤ w ρ' := Nat.cast_nonneg _
      have hm := mul_le_mul_of_nonneg_left hdiv hw_nn
      linarith only [hm,
        show w ρ' * (1 / (1 + (Real.log 2 * (γ ρ - γ ρ')) ^ 2)) =
          w ρ' / (1 + (Real.log 2 * (γ ρ - γ ρ')) ^ 2) by ring,
        show w ρ' * (4 / (1 + (ρ.im - ρ'.im) ^ 2)) =
          4 * (w ρ' / (1 + (ρ.im - ρ'.im) ^ 2)) by ring]
    have hle2 : ∑ ρ' ∈ s, 4 * (w ρ' / (1 + (ρ.im - ρ'.im) ^ 2)) =
        4 * ∑ ρ' ∈ s, w ρ' / (1 + (ρ.im - ρ'.im) ^ 2) := (Finset.mul_sum _ _ _).symm
    have hstrip := hC_strip ρ.im
    linarith only [hle1, hle2, mul_le_mul_of_nonneg_left hstrip (by norm_num : (0 : ℝ) ≤ 4)]
  have houter :
      (∑ ρ ∈ s, w ρ * ‖a ρ‖ ^ 2 * ∑ ρ' ∈ s, w ρ' / (1 + (Real.log 2 * (γ ρ - γ ρ')) ^ 2)) ≤
        4 * C_strip * (5000000 * η * (Real.log (2 / η)) ^ 2) := by
    have h1 :
        (∑ ρ ∈ s, w ρ * ‖a ρ‖ ^ 2 * ∑ ρ' ∈ s, w ρ' / (1 + (Real.log 2 * (γ ρ - γ ρ')) ^ 2)) ≤
          ∑ ρ ∈ s, (4 * C_strip) * (w ρ * ‖a ρ‖ ^ 2 * Real.log (|ρ.im| + 2)) := by
      refine Finset.sum_le_sum fun ρ hρ ↦ ?_
      have hw_nn : 0 ≤ w ρ * ‖a ρ‖ ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      have hm := mul_le_mul_of_nonneg_left (hinner ρ hρ) hw_nn
      linarith only [hm]
    have h2 : ∑ ρ ∈ s, (4 * C_strip) * (w ρ * ‖a ρ‖ ^ 2 * Real.log (|ρ.im| + 2)) =
        (4 * C_strip) * ∑ ρ ∈ s, w ρ * ‖a ρ‖ ^ 2 * Real.log (|ρ.im| + 2) :=
      (Finset.mul_sum _ _ _).symm
    have hband := hann_two_band_zero_sum_le hRH hL hη_pos hη1 hT
    have hC_nn : 0 ≤ 4 * C_strip := by
      have h0 : 0 ≤ ∑ ρ ∈ s, w ρ / (1 + ((0 : ℝ) - ρ.im) ^ 2) :=
        Finset.sum_nonneg fun ρ _ ↦ div_nonneg (Nat.cast_nonneg _) (by positivity)
      have hlog0 : 0 < Real.log (|(0 : ℝ)| + 2) := Real.log_pos (by norm_num)
      have hc0 := h0.trans (hC_strip 0)
      nlinarith only [hc0, hlog0]
    exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left hband hC_nn)
  have hsum_nn : 0 ≤ ∑ ρ ∈ s, w ρ * ‖a ρ‖ ^ 2 * ∑ ρ' ∈ s, w ρ' / (1 + (Real.log 2 * (γ ρ - γ ρ')) ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (by positivity))
  have hten : 10 * Real.log 2 *
      (∑ ρ ∈ s, w ρ * ‖a ρ‖ ^ 2 * ∑ ρ' ∈ s, w ρ' / (1 + (Real.log 2 * (γ ρ - γ ρ')) ^ 2)) ≤
      10 * (4 * C_strip * (5000000 * η * (Real.log (2 / η)) ^ 2)) := by
    calc 10 * Real.log 2 * _ ≤ 10 * 1 * _ :=
          mul_le_mul_of_nonneg_right (by linarith only [hlog2_le1]) hsum_nn
      _ = 10 * _ := by ring
      _ ≤ 10 * (4 * C_strip * (5000000 * η * (Real.log (2 / η)) ^ 2)) :=
          mul_le_mul_of_nonneg_left houter (by norm_num)
  exact hfejer.trans (hten.trans_eq (by ring))

/-- **Selberg's $L^2$ Hann-difference mean-square bound under RH** over dyadic intervals $[X, 2X]$. -/
theorem exists_hann_diff_l2_bound_of_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 4 ≤ X → ∀ L η : ℝ,
      0 < L → L ≤ 1 → 0 < η → η ≤ 1 → 1 / (10 * X) ≤ η → η / 20 ≤ L →
      IntegrableOn
        (fun x : ℝ ↦
          ((hannPsi L (x * Real.exp η) - hannPsi L x) -
            (x * Real.exp η - x) * (ExplicitPrimeAbundancy.hannLaplace L 1).re) ^ 2)
        (Set.Icc X (2 * X)) volume ∧
      ∫ x in Set.Icc X (2 * X),
        ((hannPsi L (x * Real.exp η) - hannPsi L x) -
          (x * Real.exp η - x) * (ExplicitPrimeAbundancy.hannLaplace L 1).re) ^ 2 ≤
        C * η * X ^ 2 * (Real.log (2 / η)) ^ 2 := by
  obtain ⟨C_strip, hC_strip_pos, hC_strip⟩ := exists_unit_strip_zero_sum_le
  refine ⟨1600000000 * C_strip + 80000000000, by positivity, ?_⟩
  intro X hX L η hL hL1 hη_pos hη1 hXη hLη
  have hX_pos : 0 < X := by linarith only [hX]
  obtain ⟨C_ld, hC_ld_pos, hgood⟩ := ExplicitPrimeAbundancy.exists_good_height_and_logDeriv_bound
  choose Tseq hT_gt _hT_lt hT_no hT_ld using hgood
  set u_lo : ℝ := Real.log X
  set u_hi : ℝ := Real.log X + Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr he
  have hu_lt : u_lo < u_hi := by linarith only [hlog2_pos]
  set B_tail : ℝ := 2 * 10000000000 * η * (Real.log (2 / η)) ^ 2
  have hB_tail_nn : 0 ≤ B_tail := by positivity
  set H : ℝ → ℝ := fun y ↦
    ((hannPsi L (y * Real.exp η) - hannPsi L y) -
      (y * Real.exp η - y) * (ExplicitPrimeAbundancy.hannLaplace L 1).re) ^ 2
  set g : ℝ → ℝ := fun u ↦ H (Real.exp u) / Real.exp u
  set F : ℕ → ℝ → ℝ≥0∞ := fun k u ↦
    ENNReal.ofReal (2 * ‖∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip (Tseq k)).toFinset,
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
          ((Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)) *
          Complex.exp (I * (ρ.im : ℂ) * (u : ℂ))‖ ^ 2 + B_tail)
  have hF_meas : ∀ k : ℕ, Measurable (F k) := fun k ↦ by
    refine ENNReal.continuous_ofReal.measurable.comp ?_
    have hcont : Continuous (fun u : ℝ ↦
        2 * ‖∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip (Tseq k)).toFinset,
            (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
              ((Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)) *
              Complex.exp (I * (ρ.im : ℂ) * (u : ℂ))‖ ^ 2 + B_tail) := by
      fun_prop
    exact hcont.measurable
  have hpt_le : ∀ u ∈ Set.Icc u_lo u_hi,
      ENNReal.ofReal (g u) ≤ Filter.liminf (fun k ↦ F k u) Filter.atTop := by
    intro u hu
    have hmem : Real.exp u ∈ Set.Icc X (2 * X) := by
      rw [← image_exp_Icc_log hX_pos]
      exact ⟨u, hu, rfl⟩
    set x : ℝ := Real.exp u
    have hx1 : 1 ≤ x := by linarith only [hX, hmem.1]
    have hxη1 : 1 ≤ x * Real.exp η := one_le_mul_of_one_le_of_one_le hx1 (Real.one_le_exp hη_pos.le)
    obtain ⟨hLdiff_bd, hZ_tend⟩ :=
      hann_diff_explicit_formula_tendsto hL hL1 hx1 hxη1 hC_ld_pos hT_gt hT_no hT_ld
    set Ldiff : ℂ := (1 / (2 * (π : ℂ))) *
      ∫ t : ℝ,
        (ExplicitPrimeAbundancy.hannIntegrand L (x * Real.exp η) (-(1 / 2 : ℂ) + (t : ℂ) * I) -
         ExplicitPrimeAbundancy.hannIntegrand L x (-(1 / 2 : ℂ) + (t : ℂ) * I))
    set Zlim : ℂ := ((x * Real.exp η - x : ℝ) : ℂ) * ExplicitPrimeAbundancy.hannLaplace L 1 + Ldiff -
      ((hannPsi L (x * Real.exp η) - hannPsi L x : ℝ) : ℂ)
    set Zdiff : ℕ → ℂ := fun k ↦
      ∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip (Tseq k)).toFinset,
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
          ((((x * Real.exp η : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) *
            (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ))
    have hZ_rew : ∀ k : ℕ, Zdiff k =
        ∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip (Tseq k)).toFinset,
          (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
            ((((Real.exp u * Real.exp η : ℝ) : ℂ) ^ ρ - ((Real.exp u : ℝ) : ℂ) ^ ρ) *
              (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)) := fun _ ↦ rfl
    have hZ_norm : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (2 * ‖Zdiff k‖ ^ 2 / x + B_tail))
        Filter.atTop (𝓝 (ENNReal.ofReal (2 * ‖Zlim‖ ^ 2 / x + B_tail))) := by
      refine ENNReal.continuous_ofReal.tendsto _ |>.comp ?_
      exact (((hZ_tend.norm.pow 2 |>.const_mul 2).div_const x).add_const B_tail)
    have hF_eq : ∀ k : ℕ, F k u = ENNReal.ofReal (2 * ‖Zdiff k‖ ^ 2 / x + B_tail) := fun k ↦ by
      dsimp only [F]
      have hsq := norm_sq_zdiff_div_exp_eq_trigPoly hRH (L := L) (η := η) (T := Tseq k) (u := u)
      rw [← hsq, hZ_rew k]
      congr 2
      ring
    have hlim_eq : Filter.liminf (fun k ↦ F k u) Filter.atTop =
        ENNReal.ofReal (2 * ‖Zlim‖ ^ 2 / x + B_tail) := by
      simp_rw [hF_eq]
      exact hZ_norm.liminf_eq
    rw [hlim_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hZlim_re : Zlim.re =
        (x * Real.exp η - x) * (ExplicitPrimeAbundancy.hannLaplace L 1).re + Ldiff.re -
          (hannPsi L (x * Real.exp η) - hannPsi L x) := by
      simp only [Zlim, Complex.sub_re, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hsq_split : H x ≤ 2 * (Zlim.re) ^ 2 + 2 * (Ldiff.re) ^ 2 := by
      have hid : (hannPsi L (x * Real.exp η) - hannPsi L x) -
          (x * Real.exp η - x) * (ExplicitPrimeAbundancy.hannLaplace L 1).re =
          Ldiff.re - Zlim.re := by linarith only [hZlim_re]
      dsimp only [H]
      rw [hid]
      nlinarith only [sq_nonneg (Ldiff.re + Zlim.re)]
    have hre_sq : (Zlim.re) ^ 2 ≤ ‖Zlim‖ ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg Zlim.re) (Complex.abs_re_le_norm Zlim) 2
    have hLre_sq : (Ldiff.re) ^ 2 ≤
        (hannLeftLineBoundSharp L x + hannLeftLineBoundSharp L (x * Real.exp η)) ^ 2 := by
      have h1 : |Ldiff.re| ≤ hannLeftLineBoundSharp L x + hannLeftLineBoundSharp L (x * Real.exp η) :=
        (Complex.abs_re_le_norm Ldiff).trans hLdiff_bd
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg Ldiff.re) h1 2
    have hL_bd := leftLine_sq_div_exp_le hX hL hL1 hη_pos hη1 hXη hLη hmem.1
    have hx_pos : 0 < x := Real.exp_pos u
    have hdiv1 := div_le_div_of_nonneg_right hsq_split hx_pos.le
    have hdiv2 : 2 * (Zlim.re) ^ 2 / x ≤ 2 * ‖Zlim‖ ^ 2 / x :=
      div_le_div_of_nonneg_right (by linarith only [hre_sq]) hx_pos.le
    have hdiv3 : 2 * (Ldiff.re) ^ 2 / x ≤ B_tail := by
      have h1 : (Ldiff.re) ^ 2 / x ≤ 10000000000 * η * (Real.log (2 / η)) ^ 2 :=
        (div_le_div_of_nonneg_right hLre_sq hx_pos.le).trans hL_bd
      dsimp only [B_tail]
      linarith only [h1,
        show 2 * (Ldiff.re) ^ 2 / x = 2 * ((Ldiff.re) ^ 2 / x) by ring]
    dsimp only [g]
    linarith only [hdiv1, hdiv2, hdiv3,
      show (2 * (Zlim.re) ^ 2 + 2 * (Ldiff.re) ^ 2) / x =
        2 * (Zlim.re) ^ 2 / x + 2 * (Ldiff.re) ^ 2 / x by ring]
  have hFk_int_bd : ∀ k : ℕ,
      ∫⁻ u in Set.Icc u_lo u_hi, F k u ≤
        ENNReal.ofReal ((400000000 * C_strip + 20000000000) * η * (Real.log (2 / η)) ^ 2) := by
    intro k
    set fk : ℝ → ℝ := fun u ↦
      2 * ‖∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip (Tseq k)).toFinset,
          (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
            ((Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)) *
            Complex.exp (I * (ρ.im : ℂ) * (u : ℂ))‖ ^ 2 + B_tail
    have hfk_cont : Continuous fk := by dsimp only [fk]; fun_prop
    have hfk_nn : ∀ u : ℝ, 0 ≤ fk u := fun u ↦ add_nonneg (by positivity) hB_tail_nn
    have hfk_int : IntegrableOn fk (Set.Icc u_lo u_hi) volume :=
      hfk_cont.continuousOn.integrableOn_compact isCompact_Icc
    have hlin_eq : ∫⁻ u in Set.Icc u_lo u_hi, F k u =
        ENNReal.ofReal (∫ u in Set.Icc u_lo u_hi, fk u) := by
      dsimp only [F]
      exact (ofReal_integral_eq_lintegral_ofReal hfk_int
        (Eventually.of_forall hfk_nn)).symm
    have hreal_eq : ∫ u in Set.Icc u_lo u_hi, fk u =
        (2 * ∫ u in u_lo..u_hi,
            ‖∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip (Tseq k)).toFinset,
                (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
                  ((Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)) *
                  Complex.exp (I * (ρ.im : ℂ) * (u : ℂ))‖ ^ 2) +
          B_tail * Real.log 2 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu_lt.le]
      have hint1 : IntervalIntegrable (fun u : ℝ ↦
          2 * ‖∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip (Tseq k)).toFinset,
              (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
                ((Complex.exp (ρ * (η : ℂ)) - 1) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ)) *
                Complex.exp (I * (ρ.im : ℂ) * (u : ℂ))‖ ^ 2) volume u_lo u_hi :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun _ : ℝ ↦ B_tail) volume u_lo u_hi :=
        continuous_const.intervalIntegrable _ _
      dsimp only [fk]
      rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      congr 1
      dsimp only [u_lo, u_hi]
      ring
    have hTk1 : 1 ≤ Tseq k := by linarith only [hT_gt k]
    have htrig := trigPoly_l2_bound hRH (X := X) hL hη_pos hη1 hTk1 (fun t₀ ↦ hC_strip (Tseq k) hTk1 t₀)
    have hreal_ub : ∫ u in Set.Icc u_lo u_hi, fk u ≤
        (400000000 * C_strip + 20000000000) * η * (Real.log (2 / η)) ^ 2 := by
      have hB_le : B_tail * Real.log 2 ≤ B_tail * 1 :=
        mul_le_mul_of_nonneg_left hlog2_le1 hB_tail_nn
      dsimp only [B_tail] at hB_le
      dsimp only [u_lo, u_hi] at hreal_eq
      linarith only [hreal_eq, htrig, hB_le]
    rw [hlin_eq]
    exact ENNReal.ofReal_le_ofReal hreal_ub
  have hliminf_bd :
      ∫⁻ u in Set.Icc u_lo u_hi, ENNReal.ofReal (g u) ≤
        ENNReal.ofReal ((400000000 * C_strip + 20000000000) * η * (Real.log (2 / η)) ^ 2) := by
    have h1 : ∫⁻ u in Set.Icc u_lo u_hi, ENNReal.ofReal (g u) ≤
        ∫⁻ u in Set.Icc u_lo u_hi, Filter.liminf (fun k ↦ F k u) Filter.atTop :=
      lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hpt_le))
    have h2 : ∫⁻ u in Set.Icc u_lo u_hi, Filter.liminf (fun k ↦ F k u) Filter.atTop ≤
        Filter.liminf (fun k ↦ ∫⁻ u in Set.Icc u_lo u_hi, F k u) Filter.atTop :=
      lintegral_liminf_le hF_meas
    have h3 : Filter.liminf (fun k ↦ ∫⁻ u in Set.Icc u_lo u_hi, F k u) Filter.atTop ≤
        ENNReal.ofReal ((400000000 * C_strip + 20000000000) * η * (Real.log (2 / η)) ^ 2) :=
      Filter.liminf_le_of_frequently_le (Filter.Frequently.of_forall hFk_int_bd)
        ⟨0, by simp⟩
    exact h1.trans (h2.trans h3)
  have hjac :
      ∫⁻ y in Set.Icc X (2 * X), ENNReal.ofReal (H y) ≤
        ENNReal.ofReal (4 * X ^ 2) * ∫⁻ u in Set.Icc u_lo u_hi, ENNReal.ofReal (g u) := by
    rw [← image_exp_Icc_log hX_pos]
    rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Icc
      (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt)
      (Real.exp_monotone.monotoneOn _) (fun y ↦ ENNReal.ofReal (H y))]
    calc ∫⁻ u in Set.Icc u_lo u_hi, ENNReal.ofReal (Real.exp u) * ENNReal.ofReal (H (Real.exp u))
        ≤ ∫⁻ u in Set.Icc u_lo u_hi, ENNReal.ofReal (4 * X ^ 2) * ENNReal.ofReal (g u) := by
          refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).mpr
            (Eventually.of_forall fun u hu ↦ ?_))
          have hmem : Real.exp u ∈ Set.Icc X (2 * X) := by
            rw [← image_exp_Icc_log hX_pos]; exact ⟨u, hu, rfl⟩
          have hexp_pos : 0 < Real.exp u := Real.exp_pos u
          have hexp_sq : Real.exp u * Real.exp u ≤ 4 * X ^ 2 := by
            have h1 := hmem.2
            have h2 := mul_le_mul h1 h1 hexp_pos.le (by positivity)
            linarith only [h2, show (2 * X) * (2 * X) = 4 * X ^ 2 by ring]
          have hg_nn : 0 ≤ g u := div_nonneg (sq_nonneg _) hexp_pos.le
          have hprod_le : Real.exp u * H (Real.exp u) ≤ 4 * X ^ 2 * g u := by
            have hid : Real.exp u * H (Real.exp u) = (Real.exp u * Real.exp u) * g u := by
              dsimp only [g]; field_simp [hexp_pos.ne']
            rw [hid]
            exact mul_le_mul_of_nonneg_right hexp_sq hg_nn
          rw [← ENNReal.ofReal_mul hexp_pos.le, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal hprod_le
      _ = ENNReal.ofReal (4 * X ^ 2) * ∫⁻ u in Set.Icc u_lo u_hi, ENNReal.ofReal (g u) :=
          lintegral_const_mul' (ENNReal.ofReal (4 * X ^ 2)) _ ENNReal.ofReal_ne_top
  have hfin_lhs :
      ∫⁻ y in Set.Icc X (2 * X), ENNReal.ofReal (H y) ≤
        ENNReal.ofReal ((1600000000 * C_strip + 80000000000) * η * X ^ 2 * (Real.log (2 / η)) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hliminf_bd (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (4 * X ^ 2))
    refine hjac.trans (hmul.trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    ring
  have hlt_top : ∫⁻ y in Set.Icc X (2 * X), ENNReal.ofReal (H y) < ⊤ :=
    lt_of_le_of_lt hfin_lhs ENNReal.ofReal_lt_top
  have hInt : IntegrableOn H (Set.Icc X (2 * X)) volume :=
    integrableOn_hannDiffSq hX hL hη_pos hlt_top
  refine ⟨hInt, ?_⟩
  have hboch : ENNReal.ofReal (∫ y in Set.Icc X (2 * X), H y) =
      ∫⁻ y in Set.Icc X (2 * X), ENNReal.ofReal (H y) :=
    ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ ↦ sq_nonneg _)
  rw [← hboch] at hfin_lhs
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin_lhs

/-! ### 4. Exceptional-Set Measure Bound and Almost-All Short-Interval Primes under RH -/

private lemma integral_psi_sub_theta_diff_le {X δ : ℝ} (hX : 4 ≤ X) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) :
    ∫ x in X..(2 * X),
        ((Chebyshev.psi (x + δ * x) - Chebyshev.theta (x + δ * x)) -
          (Chebyshev.psi x - Chebyshev.theta x)) ≤
      600 * δ * X * Real.sqrt X := by
  set R : ℝ → ℝ := fun t ↦ Chebyshev.psi t - Chebyshev.theta t
  have hR_mono : Monotone R := Chebyshev.psi_sub_theta_mono
  have hR_nn : ∀ t : ℝ, 0 ≤ R t := fun t ↦ sub_nonneg.mpr (Chebyshev.theta_le_psi t)
  have hrew : (fun x : ℝ ↦ R (x + δ * x) - R x) = fun x : ℝ ↦ R ((1 + δ) * x) - R x := by
    ext x; congr 2; ring
  have hInt1 : IntervalIntegrable (fun x : ℝ ↦ R ((1 + δ) * x)) volume X (2 * X) :=
    (hR_mono.comp (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (by linarith only [hδ0]))).intervalIntegrable
  have hInt2 : IntervalIntegrable R volume X (2 * X) := hR_mono.intervalIntegrable
  have hsub : ∫ x in X..(2 * X), (R (x + δ * x) - R x) =
      (∫ x in X..(2 * X), R ((1 + δ) * x)) - ∫ x in X..(2 * X), R x := by
    rw [hrew, intervalIntegral.integral_sub hInt1 hInt2]
  have h1δ_pos : 0 < 1 + δ := by linarith only [hδ0]
  have hcomp : ∫ x in X..(2 * X), R ((1 + δ) * x) =
      (1 + δ)⁻¹ * ∫ u in ((1 + δ) * X)..((1 + δ) * (2 * X)), R u := by
    have := intervalIntegral.integral_comp_mul_left R h1δ_pos.ne' (a := X) (b := 2 * X)
    simpa only [smul_eq_mul] using this
  have hnonneg_I : 0 ≤ ∫ u in ((1 + δ) * X)..((1 + δ) * (2 * X)), R u :=
    intervalIntegral.integral_nonneg (by nlinarith only [hX, h1δ_pos]) fun u _ ↦ hR_nn u
  have hle_shift : ∫ x in X..(2 * X), R ((1 + δ) * x) ≤
      ∫ u in ((1 + δ) * X)..((1 + δ) * (2 * X)), R u := by
    rw [hcomp]
    exact mul_le_of_le_one_left hnonneg_I ((inv_le_one₀ h1δ_pos).mpr (by linarith only [hδ0]))
  have hX_le1 : X ≤ (1 + δ) * X := le_mul_of_one_le_left (by linarith only [hX]) (by linarith only [hδ0])
  have h1_le2 : (1 + δ) * X ≤ (1 + δ) * (2 * X) := by nlinarith only [hX, h1δ_pos]
  have h2_le3 : 2 * X ≤ (1 + δ) * (2 * X) := by nlinarith only [hX, hδ0]
  have hsplit1 : ∫ u in X..((1 + δ) * (2 * X)), R u =
      (∫ u in X..((1 + δ) * X), R u) + ∫ u in ((1 + δ) * X)..((1 + δ) * (2 * X)), R u :=
    (intervalIntegral.integral_add_adjacent_intervals
      hR_mono.intervalIntegrable hR_mono.intervalIntegrable).symm
  have hsplit2 : ∫ u in X..((1 + δ) * (2 * X)), R u =
      (∫ u in X..(2 * X), R u) + ∫ u in (2 * X)..((1 + δ) * (2 * X)), R u :=
    (intervalIntegral.integral_add_adjacent_intervals
      hR_mono.intervalIntegrable hR_mono.intervalIntegrable).symm
  have hnn_left : 0 ≤ ∫ u in X..((1 + δ) * X), R u :=
    intervalIntegral.integral_nonneg hX_le1 fun u _ ↦ hR_nn u
  have htail_bd : ∫ u in (2 * X)..((1 + δ) * (2 * X)), R u ≤ 600 * δ * X * Real.sqrt X := by
    have hpt_bd : ∀ u ∈ Set.Icc (2 * X) ((1 + δ) * (2 * X)), R u ≤ 300 * Real.sqrt X := by
      intro u hu
      have hu1 : 1 ≤ u := by linarith only [hX, hu.1]
      have hu4X : u ≤ 4 * X := by nlinarith only [hu.2, hδ1, hX]
      have h150 := psi_sub_theta_le_const_sqrt hu1
      have hsq_u : Real.sqrt u ≤ 2 * Real.sqrt X := by
        have h1 : Real.sqrt u ≤ Real.sqrt (4 * X) := Real.sqrt_le_sqrt hu4X
        have h2 : Real.sqrt (4 * X) = 2 * Real.sqrt X := by
          rw [Real.sqrt_mul (by norm_num),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact h1.trans_eq h2
      dsimp only [R]
      linarith only [h150, hsq_u]
    have hm := intervalIntegral.integral_mono_on (μ := volume) h2_le3 hR_mono.intervalIntegrable
      (continuous_const.intervalIntegrable _ _) fun u hu ↦ hpt_bd u hu
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    have hlen : (1 + δ) * (2 * X) - 2 * X = 2 * δ * X := by ring
    rw [hlen] at hm
    linarith only [hm,
      show (2 * δ * X) * (300 * Real.sqrt X) = 600 * δ * X * Real.sqrt X by ring]
  linarith only [hsub, hle_shift, hsplit1, hsplit2, hnn_left, htail_bd]

/-- **Selberg's exceptional-set measure bound under RH**: for any $X \ge 4$ and $1/X \le \delta \le 1/4$,
the measure of $\{x \in [X, 2X] : (x, x + \delta x]\text{ has no prime}\}$ is at most
$C (\log(4/\delta))^2 / \delta$. -/
theorem exists_primeFree_measure_bound_of_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 4 ≤ X → ∀ δ : ℝ, 1 / X ≤ δ → δ ≤ 1 / 4 →
      volume {x ∈ Set.Icc X (2 * X) |
          ∀ p : ℕ, Nat.Prime p → ¬ (x < (p : ℝ) ∧ (p : ℝ) ≤ x + δ * x)} ≤
        ENNReal.ofReal (C * (Real.log (4 / δ)) ^ 2 / δ) := by
  obtain ⟨C_L2, hC_L2_pos, hL2⟩ := exists_hann_diff_l2_bound_of_rh hRH
  refine ⟨18000000 + 400 * C_L2, by positivity, ?_⟩
  intro X hX δ hδ_lo hδ_hi
  have hX_pos : 0 < X := by linarith only [hX]
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  set L : ℝ := Real.log (1 + δ) / 4
  set η : ℝ := 3 * Real.log (1 + δ) / 4
  set X' : ℝ := X * Real.exp L
  have hlog1δ_le : Real.log (1 + δ) ≤ δ := by
    linarith only [Real.log_le_sub_one_of_pos (by linarith only [hδ_pos] : 0 < 1 + δ)]
  have hlog1δ_ge : 4 / 5 * δ ≤ Real.log (1 + δ) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by linarith only [hδ_pos] : 0 < 1 + δ)
    have h2 : 4 / 5 * δ ≤ 1 - (1 + δ)⁻¹ := by
      have hid : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by field_simp [(by linarith only [hδ_pos] : 1 + δ ≠ 0)]; ring
      rw [hid, le_div_iff₀ (by linarith only [hδ_pos])]
      nlinarith only [hδ_pos, hδ_hi]
    exact h2.trans h1
  have hlog1δ_pos : 0 < Real.log (1 + δ) := Real.log_pos (by linarith only [hδ_pos])
  have hL_pos : 0 < L := by dsimp only [L]; linarith only [hlog1δ_pos]
  have hL_le_quarter : L ≤ 1 / 4 := by dsimp only [L]; linarith only [hlog1δ_le, hδ_hi]
  have hL1 : L ≤ 1 := by linarith only [hL_le_quarter]
  have hη_pos : 0 < η := by dsimp only [η]; linarith only [hlog1δ_pos]
  have hη_le_δ : η ≤ δ := by dsimp only [η]; linarith only [hlog1δ_le, hδ_pos]
  have hη1 : η ≤ 1 := by linarith only [hη_le_δ, hδ_hi]
  have hη_ge : 3 / 5 * δ ≤ η := by dsimp only [η]; linarith only [hlog1δ_ge]
  have hLη : η / 20 ≤ L := by dsimp only [L, η]; linarith only [hlog1δ_pos]
  have hexpL_ge1 : 1 ≤ Real.exp L := Real.one_le_exp hL_pos.le
  have hexpL_le2 : Real.exp L ≤ 2 := by
    have h1 := exp_sub_one_le_three_mul hL_pos.le hL1
    linarith only [h1, hL_le_quarter]
  have hX'_ge : 4 ≤ X' := by
    dsimp only [X']; nlinarith only [hX, hexpL_ge1]
  have hX'_ub : X' ≤ 2 * X := by dsimp only [X']; nlinarith only [hX_pos, hexpL_le2]
  have hX'η : 1 / (10 * X') ≤ η := by
    have h1 : 1 / (10 * X') ≤ 1 / (10 * X) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith only [hX_pos, hexpL_ge1])
    have h2 : 1 / (10 * X) ≤ δ / 10 := by
      have hm := mul_le_mul_of_nonneg_left hδ_lo (by norm_num : (0 : ℝ) ≤ 1 / 10)
      linarith only [hm, show 1 / 10 * (1 / X) = 1 / (10 * X) by ring]
    linarith only [h1, h2, hη_ge, hδ_pos]
  have hLap_lb : 7 / 8 ≤ (ExplicitPrimeAbundancy.hannLaplace L 1).re := by
    have h1 := ExplicitPrimeAbundancy.one_sub_hannLaplace_one_re_le hL_pos
    linarith only [h1, hL_le_quarter]
  have hmain_lb : ∀ x : ℝ, X ≤ x →
      (1 / 5 : ℝ) * δ * X ≤
        (x * Real.exp L * Real.exp η - x * Real.exp L) * (ExplicitPrimeAbundancy.hannLaplace L 1).re := by
    intro x hx
    have hexp_ge : η ≤ Real.exp η - 1 := by linarith only [Real.add_one_le_exp η]
    have hxL_ge : X ≤ x * Real.exp L := by nlinarith only [hx, hexpL_ge1, hX_pos]
    have hdiff_ge : (3 / 5 : ℝ) * δ * X ≤ x * Real.exp L * Real.exp η - x * Real.exp L := by
      calc (3 / 5 : ℝ) * δ * X ≤ η * X := by nlinarith only [hη_ge, hX_pos]
        _ ≤ (Real.exp η - 1) * (x * Real.exp L) :=
            mul_le_mul hexp_ge hxL_ge hX_pos.le (by linarith only [hexp_ge, hη_pos])
        _ = x * Real.exp L * Real.exp η - x * Real.exp L := by ring
    have hprod := mul_le_mul hdiff_ge hLap_lb (by norm_num) (by nlinarith only [hdiff_ge, hδ_pos, hX_pos])
    linarith only [hprod, show ((3 / 5 : ℝ) * δ * X) * (7 / 8) = (21 / 40) * δ * X by ring,
      show (1 / 5 : ℝ) * δ * X ≤ (21 / 40) * δ * X by nlinarith only [hδ_pos, hX_pos]]
  set R : ℝ → ℝ := fun t ↦ Chebyshev.psi t - Chebyshev.theta t
  set H : ℝ → ℝ := fun y ↦
    ((hannPsi L (y * Real.exp η) - hannPsi L y) -
      (y * Real.exp η - y) * (ExplicitPrimeAbundancy.hannLaplace L 1).re) ^ 2
  set E : Set ℝ := {x ∈ Set.Icc X (2 * X) |
    ∀ p : ℕ, Nat.Prime p → ¬ (x < (p : ℝ) ∧ (p : ℝ) ≤ x + δ * x)}
  set E₁ : Set ℝ := {x ∈ Set.Icc X (2 * X) | (1 / 10 : ℝ) * δ * X ≤ R (x + δ * x) - R x}
  set E₂ : Set ℝ := {y ∈ Set.Icc X' (2 * X') | (1 / 100 : ℝ) * δ ^ 2 * X ^ 2 ≤ H y}
  have hE_sub : E ⊆ E₁ ∪ ((· * Real.exp L) ⁻¹' E₂) := by
    intro x hx
    rcases hx with ⟨hx_mem, hx_np⟩
    by_cases hE1 : (1 / 10 : ℝ) * δ * X ≤ R (x + δ * x) - R x
    · exact Or.inl ⟨hx_mem, hE1⟩
    · push Not at hE1
      refine Or.inr ⟨⟨mul_le_mul_of_nonneg_right hx_mem.1 (Real.exp_pos L).le,
        (mul_le_mul_of_nonneg_right hx_mem.2 (Real.exp_pos L).le).trans_eq
          (by dsimp only [X']; ring)⟩, ?_⟩
      have hx_pos : 0 < x := by linarith only [hX, hx_mem.1]
      have hy_pos : 0 < x * Real.exp L := by positivity
      have hexp_prod : Real.exp L * Real.exp η = 1 + δ := by
        rw [← Real.exp_add, show L + η = Real.log (1 + δ) by dsimp only [L, η]; ring,
          Real.exp_log (by positivity)]
      have htheta_eq : Chebyshev.theta (x + δ * x) = Chebyshev.theta x := by
        refine le_antisymm ?_ (Chebyshev.theta_mono (by nlinarith only [hx_pos, hδ_pos]))
        by_contra hgt
        push Not at hgt
        obtain ⟨p, hp, hpx1, hpx2⟩ := Chebyshev.exists_prime_Ioc_floor_of_theta_lt hgt
        exact hx_np p hp ⟨hpx1, hpx2⟩
      have hpsi_bd : hannPsi L (x * Real.exp L * Real.exp η) - hannPsi L (x * Real.exp L) ≤
          R (x + δ * x) - R x := by
        have h1 : hannPsi L (x * Real.exp L * Real.exp η) ≤ Chebyshev.psi (x + δ * x) := by
          have hps := hannPsi_le_psi hL_pos (by positivity : 0 < x * Real.exp L * Real.exp η)
          have hxy : x * Real.exp L * Real.exp η = x + δ * x := by
            calc x * Real.exp L * Real.exp η = x * (Real.exp L * Real.exp η) := by ring
              _ = x * (1 + δ) := by rw [hexp_prod]
              _ = x + δ * x := by ring
          exact hps.trans_eq (congrArg Chebyshev.psi hxy)
        have h2 : Chebyshev.psi x ≤ hannPsi L (x * Real.exp L) :=
          psi_le_hannPsi_mul_exp hL_pos hx_pos
        dsimp only [R]
        linarith only [h1, h2, htheta_eq]
      have hM_lb := hmain_lb x hx_mem.1
      have hsub_ge : (1 / 10 : ℝ) * δ * X ≤
          (x * Real.exp L * Real.exp η - x * Real.exp L) * (ExplicitPrimeAbundancy.hannLaplace L 1).re -
            (hannPsi L (x * Real.exp L * Real.exp η) - hannPsi L (x * Real.exp L)) := by
        linarith only [hM_lb, hpsi_bd, hE1]
      have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (1 / 10 : ℝ) * δ * X) hsub_ge 2
      have hH_eq : H (x * Real.exp L) =
          ((x * Real.exp L * Real.exp η - x * Real.exp L) * (ExplicitPrimeAbundancy.hannLaplace L 1).re -
            (hannPsi L (x * Real.exp L * Real.exp η) - hannPsi L (x * Real.exp L))) ^ 2 := by
        dsimp only [H]; ring
      rw [← hH_eq] at hsq
      linarith only [hsq, show ((1 / 10 : ℝ) * δ * X) ^ 2 = (1 / 100 : ℝ) * δ ^ 2 * X ^ 2 by ring]
  have hlog4δ_ge1 : 1 ≤ Real.log (4 / δ) := by
    have he1 : Real.exp 1 ≤ 4 / δ := by
      have he3 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
      have h16 : (16 : ℝ) ≤ 4 / δ := by rw [le_div_iff₀ hδ_pos]; linarith only [hδ_hi]
      linarith only [he3, h16]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr he1
  have hlog4δ_sq : 1 ≤ (Real.log (4 / δ)) ^ 2 := by nlinarith only [hlog4δ_ge1]
  have hE1_bd : volume E₁ ≤ ENNReal.ofReal (18000000 * (Real.log (4 / δ)) ^ 2 / δ) := by
    by_cases hcase : 300 * Real.sqrt X < (1 / 10 : ℝ) * δ * X
    · have hE1_empty : E₁ = ∅ := by
        ext x
        simp only [E₁, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hx_mem hge
        have hx0 : 0 ≤ x := by linarith only [hX, hx_mem.1]
        have hx1 : 1 ≤ x + δ * x := by nlinarith only [hX, hx_mem.1, hδ_pos]
        have hx4X : x + δ * x ≤ 4 * X := by nlinarith only [hx_mem.2, hδ_hi, hδ_pos, hx0, hX]
        have hR_le : R (x + δ * x) ≤ 300 * Real.sqrt X := by
          have h150 := psi_sub_theta_le_const_sqrt hx1
          have hsq : Real.sqrt (x + δ * x) ≤ 2 * Real.sqrt X := by
            calc Real.sqrt (x + δ * x) ≤ Real.sqrt (4 * X) := Real.sqrt_le_sqrt hx4X
              _ = 2 * Real.sqrt X := by
                  rw [Real.sqrt_mul (by norm_num),
                    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          dsimp only [R]
          linarith only [h150, hsq]
        have hR_nn : 0 ≤ R x := sub_nonneg.mpr (Chebyshev.theta_le_psi x)
        linarith only [hcase, hge, hR_le, hR_nn]
      rw [hE1_empty, measure_empty]
      exact zero_le
    · push Not at hcase
      have hsqrt_le : Real.sqrt X ≤ 3000 / δ := by
        have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX_pos.le
        have h1 : δ * Real.sqrt X * Real.sqrt X ≤ 3000 * Real.sqrt X := by
          calc δ * Real.sqrt X * Real.sqrt X = δ * (Real.sqrt X * Real.sqrt X) := by ring
            _ = δ * X := by rw [hsq]
            _ ≤ 3000 * Real.sqrt X := by linarith only [hcase]
        have hsqrt_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
        rw [le_div_iff₀ hδ_pos]
        nlinarith only [h1, hsqrt_pos]
      set f₁ : ℝ → ℝ := fun x ↦ R (x + δ * x) - R x
      have hf₁_nn : ∀ x : ℝ, 0 ≤ f₁ x := fun x ↦ by
        rcases le_or_gt 0 x with hx0 | hx0
        · exact sub_nonneg.mpr (Chebyshev.psi_sub_theta_mono (by nlinarith only [hx0, hδ_pos]))
        · have hx1 : x + δ * x ≤ 1 := by nlinarith only [hx0, hδ_pos, hδ_hi]
          have hR0 : R x = 0 := by
            dsimp only [R]
            rw [Chebyshev.psi_eq_zero_of_lt_two (by linarith only [hx0]),
              Chebyshev.theta_eq_zero_of_lt_two (by linarith only [hx0]), sub_zero]
          have hR1 : R (x + δ * x) = 0 := by
            dsimp only [R]
            rw [Chebyshev.psi_eq_zero_of_lt_two (by linarith only [hx1]),
              Chebyshev.theta_eq_zero_of_lt_two (by linarith only [hx1]), sub_zero]
          dsimp only [f₁]; rw [hR0, hR1, sub_zero]
      have hR_mono : Monotone R := Chebyshev.psi_sub_theta_mono
      have hf₁_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (f₁ x)) := by
        refine ENNReal.continuous_ofReal.measurable.comp ?_
        have hm1 : Measurable (fun x : ℝ ↦ R (x + δ * x)) :=
          hR_mono.measurable.comp (by fun_prop)
        exact hm1.sub hR_mono.measurable
      have hf₁_int : IntegrableOn f₁ (Set.Icc X (2 * X)) volume := by
        have hi1 : IntegrableOn (fun x : ℝ ↦ R (x + δ * x)) (Set.Icc X (2 * X)) volume := by
          have hmono : MonotoneOn (fun x : ℝ ↦ R (x + δ * x)) (Set.Icc X (2 * X)) := fun _ _ _ _ hab ↦
            hR_mono (by nlinarith only [hab, hδ_pos])
          exact hmono.integrableOn_isCompact isCompact_Icc
        have hi2 : IntegrableOn R (Set.Icc X (2 * X)) volume :=
          (hR_mono.monotoneOn _).integrableOn_isCompact isCompact_Icc
        exact hi1.sub hi2
      have hlin1 : ∫⁻ x in Set.Icc X (2 * X), ENNReal.ofReal (f₁ x) ≤
          ENNReal.ofReal (600 * δ * X * Real.sqrt X) := by
        have hboch : ENNReal.ofReal (∫ x in Set.Icc X (2 * X), f₁ x) =
            ∫⁻ x in Set.Icc X (2 * X), ENNReal.ofReal (f₁ x) :=
          ofReal_integral_eq_lintegral_ofReal hf₁_int (Eventually.of_forall hf₁_nn)
        rw [← hboch, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith only [hX])]
        exact ENNReal.ofReal_le_ofReal (integral_psi_sub_theta_diff_le hX hδ_pos.le hδ_hi)
      have hmarkov := MeasureTheory.meas_ge_le_lintegral_div (μ := volume.restrict (Set.Icc X (2 * X)))
        hf₁_meas.aemeasurable (ENNReal.ofReal_pos.mpr (by positivity : 0 < (1 / 10 : ℝ) * δ * X)).ne'
        ENNReal.ofReal_ne_top
      have hmeas_E1 : volume E₁ =
          (volume.restrict (Set.Icc X (2 * X)))
            {x | ENNReal.ofReal ((1 / 10 : ℝ) * δ * X) ≤ ENNReal.ofReal (f₁ x)} := by
        have hset : E₁ = {x | ENNReal.ofReal ((1 / 10 : ℝ) * δ * X) ≤ ENNReal.ofReal (f₁ x)} ∩
            Set.Icc X (2 * X) := by
          ext x
          simp only [E₁, Set.mem_inter_iff, Set.mem_ofPred_eq, f₁,
            ENNReal.ofReal_le_ofReal_iff (hf₁_nn x)]
          tauto
        rw [Measure.restrict_apply' measurableSet_Icc, hset]
      rw [← hmeas_E1] at hmarkov
      refine hmarkov.trans ?_
      have hdiv_le : (∫⁻ x in Set.Icc X (2 * X), ENNReal.ofReal (f₁ x)) /
            ENNReal.ofReal ((1 / 10 : ℝ) * δ * X) ≤
          ENNReal.ofReal (600 * δ * X * Real.sqrt X) / ENNReal.ofReal ((1 / 10 : ℝ) * δ * X) :=
        ENNReal.div_le_div_right hlin1 _
      refine hdiv_le.trans ?_
      rw [← ENNReal.ofReal_div_of_pos (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hid : (600 * δ * X * Real.sqrt X) / ((1 / 10 : ℝ) * δ * X) = 6000 * Real.sqrt X := by
        field_simp [hδ_pos.ne', hX_pos.ne']; ring
      rw [hid]
      have h1 : 6000 * Real.sqrt X ≤ 18000000 / δ := by
        have := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 6000)
        linarith only [this, show 6000 * (3000 / δ) = 18000000 / δ by ring]
      have h2 : 18000000 / δ ≤ 18000000 * (Real.log (4 / δ)) ^ 2 / δ := by
        calc 18000000 / δ = (18000000 * 1) / δ := by ring
          _ ≤ (18000000 * (Real.log (4 / δ)) ^ 2) / δ := by gcongr
          _ = 18000000 * (Real.log (4 / δ)) ^ 2 / δ := by ring
      exact h1.trans h2
  have hE2_bd : volume ((· * Real.exp L) ⁻¹' E₂) ≤
      ENNReal.ofReal (400 * C_L2 * (Real.log (4 / δ)) ^ 2 / δ) := by
    rw [Real.volume_preimage_mul_right (Real.exp_pos L).ne']
    have hinv_le1 : ENNReal.ofReal |(Real.exp L)⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr (Real.exp_pos L))]
      exact ENNReal.ofReal_le_one.mpr ((inv_le_one₀ (Real.exp_pos L)).mpr hexpL_ge1)
    have hmul_le : ENNReal.ofReal |(Real.exp L)⁻¹| * volume E₂ ≤ volume E₂ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hinv_le1 zero_le
    refine hmul_le.trans ?_
    obtain ⟨hInt_H, hH_bd⟩ := hL2 X' hX'_ge L η hL_pos hL1 hη_pos hη1 hX'η hLη
    have hf2_meas : AEMeasurable (fun y : ℝ ↦ ENNReal.ofReal (H y))
        (volume.restrict (Set.Icc X' (2 * X'))) :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable hInt_H.aestronglyMeasurable.aemeasurable
    have hmarkov := MeasureTheory.meas_ge_le_lintegral_div hf2_meas
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < (1 / 100 : ℝ) * δ ^ 2 * X ^ 2)).ne'
      ENNReal.ofReal_ne_top
    have hmeas_E2 : volume E₂ =
        (volume.restrict (Set.Icc X' (2 * X')))
          {y | ENNReal.ofReal ((1 / 100 : ℝ) * δ ^ 2 * X ^ 2) ≤ ENNReal.ofReal (H y)} := by
      have hset : E₂ = {y | ENNReal.ofReal ((1 / 100 : ℝ) * δ ^ 2 * X ^ 2) ≤ ENNReal.ofReal (H y)} ∩
          Set.Icc X' (2 * X') := by
        ext y
        simp only [E₂, Set.mem_inter_iff, Set.mem_ofPred_eq, H,
          ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)]
        tauto
      rw [Measure.restrict_apply' measurableSet_Icc, hset]
    rw [← hmeas_E2] at hmarkov
    refine hmarkov.trans ?_
    have hboch : ENNReal.ofReal (∫ y in Set.Icc X' (2 * X'), H y) =
        ∫⁻ y in Set.Icc X' (2 * X'), ENNReal.ofReal (H y) :=
      ofReal_integral_eq_lintegral_ofReal hInt_H (Eventually.of_forall fun _ ↦ sq_nonneg _)
    rw [← hboch]
    have hdiv_le : ENNReal.ofReal (∫ y in Set.Icc X' (2 * X'), H y) /
          ENNReal.ofReal ((1 / 100 : ℝ) * δ ^ 2 * X ^ 2) ≤
        ENNReal.ofReal (C_L2 * η * X' ^ 2 * (Real.log (2 / η)) ^ 2) /
          ENNReal.ofReal ((1 / 100 : ℝ) * δ ^ 2 * X ^ 2) :=
      ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hH_bd) _
    refine hdiv_le.trans ?_
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog_ηδ : (Real.log (2 / η)) ^ 2 ≤ (Real.log (4 / δ)) ^ 2 := by
      have hlog_ge0 : 0 ≤ Real.log (2 / η) := by
        refine Real.log_nonneg ?_
        rw [one_le_div hη_pos]
        linarith only [hη1]
      have h2η_le : 2 / η ≤ 4 / δ := by
        rw [div_le_div_iff₀ hη_pos hδ_pos]
        linarith only [hη_ge, hδ_pos]
      exact pow_le_pow_left₀ hlog_ge0 (Real.log_le_log (by positivity) h2η_le) 2
    have hX'_sq : X' ^ 2 ≤ 4 * X ^ 2 := by
      have h1 : 0 ≤ X' := by positivity
      have h2 : X' ^ 2 ≤ (2 * X) ^ 2 := pow_le_pow_left₀ h1 hX'_ub 2
      linarith only [h2, show (2 * X) ^ 2 = 4 * X ^ 2 by ring]
    have hnum_le : C_L2 * η * X' ^ 2 * (Real.log (2 / η)) ^ 2 ≤
        4 * C_L2 * δ * X ^ 2 * (Real.log (4 / δ)) ^ 2 := by
      calc C_L2 * η * X' ^ 2 * (Real.log (2 / η)) ^ 2
          ≤ C_L2 * δ * (4 * X ^ 2) * (Real.log (4 / δ)) ^ 2 := by gcongr
        _ = 4 * C_L2 * δ * X ^ 2 * (Real.log (4 / δ)) ^ 2 := by ring
    have hdiv_ub := div_le_div_of_nonneg_right hnum_le (by positivity : (0 : ℝ) ≤ (1 / 100 : ℝ) * δ ^ 2 * X ^ 2)
    have hid : (4 * C_L2 * δ * X ^ 2 * (Real.log (4 / δ)) ^ 2) / ((1 / 100 : ℝ) * δ ^ 2 * X ^ 2) =
        400 * C_L2 * (Real.log (4 / δ)) ^ 2 / δ := by
      field_simp [hδ_pos.ne', hX_pos.ne']; ring
    exact hdiv_ub.trans_eq hid
  have hsum := (measure_mono hE_sub).trans ((measure_union_le _ _).trans (add_le_add hE1_bd hE2_bd))
  refine hsum.trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

/-- **Selberg's almost-all short-interval prime theorem under RH**: for any function $\varphi(X) \to \infty$,
almost every $x \in [X, 2X]$ has a prime in $(x, x + \varphi(X) (\log X)^2]$. -/
theorem exists_almost_all_shortInterval_prime_of_rh (hRH : RiemannHypothesis)
    {φ : ℝ → ℝ} (hφ_top : Tendsto φ Filter.atTop Filter.atTop) :
    Tendsto
      (fun X : ℝ ↦
        (volume {x ∈ Set.Icc X (2 * X) |
          ∀ p : ℕ, Nat.Prime p → ¬ (x < (p : ℝ) ∧ (p : ℝ) ≤ x + φ X * (Real.log X) ^ 2)}).toReal / X)
      Filter.atTop (𝓝 0) := by
  obtain ⟨C, hC_pos, hpf⟩ := exists_primeFree_measure_bound_of_rh hRH
  have hsqrt_top : Tendsto Real.sqrt Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨(max b 0) ^ 2, fun x hx ↦
      (le_max_left b 0).trans ((Real.le_sqrt (le_max_right b 0) (le_trans (sq_nonneg _) hx)).mpr hx)⟩
  have h16_tend : Tendsto (fun X : ℝ ↦ 16 / Real.sqrt X) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_top
  have hlog_div : Tendsto (fun X : ℝ ↦ (Real.log X) ^ 2 / X) Filter.atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ h16_tend
    · filter_upwards [Filter.eventually_ge_atTop (16 : ℝ)] with X hX16
      exact div_nonneg (sq_nonneg _) (by linarith only [hX16])
    · filter_upwards [Filter.eventually_ge_atTop (16 : ℝ)] with X hX16
      have hX_pos : 0 < X := by linarith only [hX16]
      have h4_le : (2 : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
        have h1 : (2 : ℝ) ^ 4 ≤ (X ^ (1 / 4 : ℝ)) ^ 4 := by
          rw [← Real.rpow_natCast (X ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hX_pos.le]
          norm_num
          linarith only [hX16]
        by_contra hlt
        push Not at hlt
        have hp := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hX_pos.le _) (by norm_num : 4 ≠ 0)
        linarith only [h1, hp]
      have hlog_le : Real.log X ≤ 4 * X ^ (1 / 4 : ℝ) := by
        have h1 : Real.log (X ^ (1 / 4 : ℝ)) ≤ X ^ (1 / 4 : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos _)
        have h2 : Real.log X = 4 * Real.log (X ^ (1 / 4 : ℝ)) := by
          rw [Real.log_rpow hX_pos]; ring
        linarith only [h1, h2]
      have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith only [hX16])
      have hsq_le : (Real.log X) ^ 2 ≤ 16 * Real.sqrt X := by
        calc (Real.log X) ^ 2 ≤ (4 * X ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
          _ = 16 * (X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ)) := by ring
          _ = 16 * Real.sqrt X := by
              rw [← Real.rpow_add hX_pos, Real.sqrt_eq_rpow]
              congr 2; norm_num
      have hsqrt_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
      have hdiv : (Real.log X) ^ 2 / X ≤ (16 * Real.sqrt X) / X :=
        div_le_div_of_nonneg_right hsq_le hX_pos.le
      refine hdiv.trans_eq ?_
      have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX_pos.le
      field_simp [hsqrt_pos.ne', hX_pos.ne']
      linarith only [hsq]
  have hmain_ub : Tendsto (fun X : ℝ ↦ 16 * C * ((Real.log X) ^ 2 / X) + 8 * C / φ X)
      Filter.atTop (𝓝 0) := by
    have ht1 : Tendsto (fun X : ℝ ↦ 16 * C * ((Real.log X) ^ 2 / X)) Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using hlog_div.const_mul (16 * C)
    have ht2 : Tendsto (fun X : ℝ ↦ 8 * C / φ X) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hφ_top
    simpa only [add_zero] using ht1.add ht2
  refine squeeze_zero' ?_ ?_ hmain_ub
  · filter_upwards [Filter.eventually_ge_atTop (10 : ℝ)] with X hX10
    exact div_nonneg ENNReal.toReal_nonneg (by linarith only [hX10])
  · filter_upwards [Filter.eventually_ge_atTop (10 : ℝ),
        hφ_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with X hX10 hφ1
    have hX4 : 4 ≤ X := by linarith only [hX10]
    have hX_pos : 0 < X := by linarith only [hX10]
    have hlogX_ge2 : 2 ≤ Real.log X := by
      have he2 : Real.exp 2 < 8 := by
        have he : Real.exp 1 < 2.72 := by linarith only [Real.exp_one_lt_d9]
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith only [he, Real.exp_pos 1]
      exact (Real.le_log_iff_exp_le hX_pos).mpr (by linarith only [he2, hX10])
    have hlogX_sq4 : 4 ≤ (Real.log X) ^ 2 := by nlinarith only [hlogX_ge2]
    set δ : ℝ := min (1 / 4) (φ X * (Real.log X) ^ 2 / (2 * X))
    have hδ_hi : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_lo : 1 / X ≤ δ := by
      refine le_min (by rw [div_le_div_iff₀ hX_pos (by norm_num)]; linarith only [hX10]) ?_
      have h1 : 4 ≤ φ X * (Real.log X) ^ 2 := by nlinarith only [hφ1, hlogX_sq4]
      rw [div_le_div_iff₀ hX_pos (by positivity)]
      nlinarith only [h1, hX_pos]
    have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
    have hsub_set :
        {x ∈ Set.Icc X (2 * X) |
          ∀ p : ℕ, Nat.Prime p → ¬ (x < (p : ℝ) ∧ (p : ℝ) ≤ x + φ X * (Real.log X) ^ 2)} ⊆
        {x ∈ Set.Icc X (2 * X) |
          ∀ p : ℕ, Nat.Prime p → ¬ (x < (p : ℝ) ∧ (p : ℝ) ≤ x + δ * x)} := by
      intro x hx
      refine ⟨hx.1, fun p hp hpx ↦ hx.2 p hp ⟨hpx.1, hpx.2.trans ?_⟩⟩
      have h1 : δ * x ≤ (φ X * (Real.log X) ^ 2 / (2 * X)) * (2 * X) :=
        mul_le_mul (min_le_right _ _) hx.1.2 (by linarith only [hX_pos, hx.1.1])
          (by positivity)
      have h2 : (φ X * (Real.log X) ^ 2 / (2 * X)) * (2 * X) = φ X * (Real.log X) ^ 2 := by
        field_simp [hX_pos.ne']
      linarith only [h1, h2]
    have hmeas_le :
        volume {x ∈ Set.Icc X (2 * X) |
          ∀ p : ℕ, Nat.Prime p → ¬ (x < (p : ℝ) ∧ (p : ℝ) ≤ x + φ X * (Real.log X) ^ 2)} ≤
          ENNReal.ofReal (C * (Real.log (4 / δ)) ^ 2 / δ) :=
      (measure_mono hsub_set).trans (hpf X hX4 δ hδ_lo hδ_hi)
    have htoReal :
        (volume {x ∈ Set.Icc X (2 * X) |
          ∀ p : ℕ, Nat.Prime p → ¬ (x < (p : ℝ) ∧ (p : ℝ) ≤ x + φ X * (Real.log X) ^ 2)}).toReal ≤
          C * (Real.log (4 / δ)) ^ 2 / δ :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hdivX := div_le_div_of_nonneg_right htoReal hX_pos.le
    refine hdivX.trans ?_
    have hlog4δ_sq : (Real.log (4 / δ)) ^ 2 ≤ 4 * (Real.log X) ^ 2 := by
      have h1 : Real.log (4 / δ) ≤ 2 * Real.log X := by
        have h4δ : 4 / δ ≤ X ^ 2 := by
          have h1' : 4 / δ ≤ 4 * X := by
            rw [div_le_iff₀ hδ_pos]
            have hm := mul_le_mul_of_nonneg_right hδ_lo (by linarith only [hX_pos] : 0 ≤ 4 * X)
            linarith only [hm, show (1 / X) * (4 * X) = 4 by field_simp [hX_pos.ne']]
          have h2' : 4 * X ≤ X ^ 2 := by nlinarith only [hX4]
          exact h1'.trans h2'
        calc Real.log (4 / δ) ≤ Real.log (X ^ 2) := Real.log_le_log (by positivity) h4δ
          _ = 2 * Real.log X := by rw [Real.log_pow, Nat.cast_ofNat]
      have hlog4δ_nn : 0 ≤ Real.log (4 / δ) := by
        refine Real.log_nonneg ?_; rw [one_le_div hδ_pos]; linarith only [hδ_hi]
      calc (Real.log (4 / δ)) ^ 2 ≤ (2 * Real.log X) ^ 2 := pow_le_pow_left₀ hlog4δ_nn h1 2
        _ = 4 * (Real.log X) ^ 2 := by ring
    have hnum_le : C * (Real.log (4 / δ)) ^ 2 / δ / X ≤ 4 * C * (Real.log X) ^ 2 / (δ * X) := by
      have hid1 : C * (Real.log (4 / δ)) ^ 2 / δ / X = C * (Real.log (4 / δ)) ^ 2 / (δ * X) := by
        field_simp [hδ_pos.ne', hX_pos.ne']
      rw [hid1]
      have h1 : C * (Real.log (4 / δ)) ^ 2 ≤ 4 * C * (Real.log X) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hlog4δ_sq hC_pos.le
        linarith only [this]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    refine hnum_le.trans ?_
    rcases le_total (1 / 4 : ℝ) (φ X * (Real.log X) ^ 2 / (2 * X)) with hmin | hmin
    · have hδ_eq : δ = 1 / 4 := min_eq_left hmin
      have hid : 4 * C * (Real.log X) ^ 2 / (δ * X) = 16 * C * ((Real.log X) ^ 2 / X) := by
        rw [hδ_eq]; field_simp [hX_pos.ne']; norm_num
      rw [hid]
      exact le_add_of_nonneg_right (by positivity)
    · have hδ_eq : δ = φ X * (Real.log X) ^ 2 / (2 * X) := min_eq_right hmin
      have hφ_pos : 0 < φ X := by linarith only [hφ1]
      have hlogsq_pos : 0 < (Real.log X) ^ 2 := by positivity
      have hid : 4 * C * (Real.log X) ^ 2 / (δ * X) = 8 * C / φ X := by
        rw [hδ_eq]
        field_simp [hX_pos.ne', hφ_pos.ne', hlogsq_pos.ne']
        norm_num
      rw [hid]
      exact le_add_of_nonneg_left (by positivity)

/-! ### 5. Selberg's and Cramér's Prime-Gap Second Moments under RH -/

private lemma finset_sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have hun : s ∪ t = s ∪ (t \ s) := Finset.union_sdiff_self_eq_union.symm
  rw [hun, Finset.sum_union disjoint_sdiff_self_right]
  have hsdiff : ∑ x ∈ t \ s, f x ≤ ∑ x ∈ t, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x _ _ ↦ hf x
  linarith only [hsdiff]

private lemma finset_sum_biUnion_le {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (s : Finset ι) (B : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion B, f x ≤ ∑ i ∈ s, ∑ x ∈ B i, f x := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (finset_sum_union_le _ _ f hf).trans (by linarith only [ih])

private lemma sum_two_pow_le : ∀ K : ℕ, ∑ k ∈ Finset.range K, (2 : ℝ) ^ k ≤ (2 : ℝ) ^ K
  | 0 => by simp
  | K + 1 => by
    rw [Finset.sum_range_succ, pow_succ]
    linarith only [sum_two_pow_le K]

private lemma nth_prime_le_self : ∀ n : ℕ, n ≤ Nat.nth Nat.Prime n
  | 0 => Nat.zero_le _
  | n + 1 =>
      Nat.succ_le_of_lt (lt_of_le_of_lt (nth_prime_le_self n)
        ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self n)))

private lemma nth_prime_succ_le_of_lt {n p : ℕ} (hp : p.Prime)
    (hgt : Nat.nth Nat.Prime n < p) : Nat.nth Nat.Prime (n + 1) ≤ p := by
  have hcount : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  have hlt : n < Nat.count Nat.Prime p :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
      (show Nat.nth Nat.Prime n < Nat.nth Nat.Prime (Nat.count Nat.Prime p) by rwa [hcount])
  exact ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hlt).trans_eq hcount

private lemma two_sqrt_log_le_div_eight {Y : ℝ} (hY : (2 : ℝ) ^ 28 ≤ Y) :
    2 * Real.sqrt (2 * Y) * Real.log (2 * Y) ≤ Y / 8 := by
  have hY_pos : 0 < Y := lt_of_lt_of_le (by positivity) hY
  set u : ℝ := Real.sqrt (Real.sqrt (2 * Y))
  have hu_pos : 0 < u := by positivity
  have hu2 : u ^ 2 = Real.sqrt (2 * Y) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = 2 * Y := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = Real.sqrt (2 * Y) ^ 2 := by rw [hu2]
      _ = 2 * Y := Real.sq_sqrt (by positivity)
  have hu_ge128 : 128 ≤ u := by
    have hpow : (128 : ℝ) ^ 4 ≤ u ^ 4 := by
      rw [hu4]; linarith only [hY, show (128 : ℝ) ^ 4 ≤ 2 * (2 : ℝ) ^ 28 by norm_num]
    by_contra hlt
    push Not at hlt
    have hp := pow_lt_pow_left₀ hlt hu_pos.le (by norm_num : 4 ≠ 0)
    linarith only [hpow, hp]
  have hlog_le : Real.log (2 * Y) ≤ 4 * u := by
    have h1 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    have h2 : Real.log (2 * Y) = 4 * Real.log u := by
      calc Real.log (2 * Y) = Real.log (u ^ 4) := by rw [hu4]
        _ = 4 * Real.log u := by rw [Real.log_pow, Nat.cast_ofNat]
    linarith only [h1, h2]
  have hprod : 2 * Real.sqrt (2 * Y) * Real.log (2 * Y) ≤ 8 * u ^ 3 := by
    rw [← hu2]
    have h1 : 2 * u ^ 2 * Real.log (2 * Y) ≤ 2 * u ^ 2 * (4 * u) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    linarith only [h1, show 2 * u ^ 2 * (4 * u) = 8 * u ^ 3 by ring]
  have hu_step : 16 * (8 * u ^ 3) ≤ u ^ 4 := by
    have h1 : 128 * u ^ 3 ≤ u * u ^ 3 := mul_le_mul_of_nonneg_right hu_ge128 (by positivity)
    linarith only [h1, show u * u ^ 3 = u ^ 4 by ring, show 16 * (8 * u ^ 3) = 128 * u ^ 3 by ring]
  linarith only [hprod, hu_step, hu4]

private lemma exists_dyadic_sum_primeGap_sq_le_of_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, (2 : ℝ) ^ 28 ≤ Y →
      ∑ n ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter
          (fun k ↦ Y ≤ (Nat.nth Nat.Prime k : ℝ) ∧ (Nat.nth Nat.Prime k : ℝ) ≤ 2 * Y),
          (PaperLib.Nat.primeGap n : ℝ) ^ 2 ≤
        C * Y * (Real.log Y) ^ 3 := by
  obtain ⟨C_pf, hC_pf_pos, hpf⟩ := exists_primeFree_measure_bound_of_rh hRH
  refine ⟨1536 * C_pf + 192, by positivity, fun Y hY ↦ ?_⟩
  have hY4 : 4 ≤ Y := by linarith only [hY, show (4 : ℝ) ≤ (2 : ℝ) ^ 28 by norm_num]
  have hY_pos : 0 < Y := by positivity
  have hlogY_ge1 : 1 ≤ Real.log Y := by
    have he : Real.exp 1 ≤ Y := by
      have he3 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
      linarith only [he3, hY, show (3 : ℝ) ≤ (2 : ℝ) ^ 28 by norm_num]
    exact (Real.le_log_iff_exp_le hY_pos).mpr he
  have hlog2Y_gt1 : 1 ≤ Real.log (2 * Y) :=
    hlogY_ge1.trans (Real.log_le_log hY_pos (by linarith only [hY_pos]))
  set SY : Finset ℕ := (Finset.range (⌊2 * Y⌋₊ + 1)).filter
    (fun k ↦ Y ≤ (Nat.nth Nat.Prime k : ℝ) ∧ (Nat.nth Nat.Prime k : ℝ) ≤ 2 * Y)
  have hgap_ub : ∀ n ∈ SY, (PaperLib.Nat.primeGap n : ℝ) ≤ Y / 8 := by
    intro n hn
    have hmem := (Finset.mem_filter.mp hn).2
    have hpn1 : 2 ≤ (Nat.nth Nat.Prime n : ℝ) := by
      have : 2 ≤ Nat.nth Nat.Prime n := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n).two_le
      exact_mod_cast this
    have hcr := primeGap_le_two_sqrt_log_of_rh hRH n
    have hsq_le : Real.sqrt (Nat.nth Nat.Prime n : ℝ) ≤ Real.sqrt (2 * Y) :=
      Real.sqrt_le_sqrt hmem.2
    have hlog_le : Real.log (Nat.nth Nat.Prime n : ℝ) ≤ Real.log (2 * Y) :=
      Real.log_le_log (by positivity) hmem.2
    have hprod : 2 * Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ) ≤
        2 * Real.sqrt (2 * Y) * Real.log (2 * Y) := by
      have hlog_nn : 0 ≤ Real.log (Nat.nth Nat.Prime n : ℝ) := Real.log_nonneg (by linarith only [hpn1])
      exact mul_le_mul (by linarith only [hsq_le]) hlog_le hlog_nn (by positivity)
    exact hcr.trans (hprod.trans (two_sqrt_log_le_div_eight hY))
  set S_small : Finset ℕ := SY.filter (fun n ↦ PaperLib.Nat.primeGap n < 8)
  set J : ℕ := Nat.log 2 ⌊Y / 8⌋₊ + 1
  set B : ℕ → Finset ℕ := fun j ↦
    SY.filter (fun n ↦ 2 ^ j ≤ PaperLib.Nat.primeGap n ∧ PaperLib.Nat.primeGap n < 2 ^ (j + 1))
  have hcov : SY ⊆ S_small ∪ (Finset.Ico 3 J).biUnion B := by
    intro n hn
    by_cases hlt : PaperLib.Nat.primeGap n < 8
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hlt⟩)
    · push Not at hlt
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Nat.log 2 (PaperLib.Nat.primeGap n), ?_, ?_⟩)
      · have hlog3 : 3 ≤ Nat.log 2 (PaperLib.Nat.primeGap n) := by
          have : Nat.log 2 8 ≤ Nat.log 2 (PaperLib.Nat.primeGap n) := Nat.log_mono_right hlt
          simpa only [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.log_pow (by norm_num : 1 < 2) 3] using this
        have hgap_nat : PaperLib.Nat.primeGap n ≤ ⌊Y / 8⌋₊ := Nat.le_floor (hgap_ub n hn)
        have hlogJ : Nat.log 2 (PaperLib.Nat.primeGap n) < J :=
          Nat.lt_succ_of_le (Nat.log_mono_right hgap_nat)
        exact Finset.mem_Ico.mpr ⟨hlog3, hlogJ⟩
      · refine Finset.mem_filter.mpr ⟨hn, ?_, ?_⟩
        · exact Nat.pow_log_le_self 2 (by omega)
        · exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hdisj_B : Set.PairwiseDisjoint (↑(Finset.Ico 3 J) : Set ℕ) B := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun n hn1 hn2 ↦ ?_
    have h1 := (Finset.mem_filter.mp hn1).2
    have h2 := (Finset.mem_filter.mp hn2).2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hp : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have hp : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) hlt
      omega
  have hsplit_sum :
      ∑ n ∈ SY, (PaperLib.Nat.primeGap n : ℝ) ^ 2 ≤
        (∑ n ∈ S_small, (PaperLib.Nat.primeGap n : ℝ) ^ 2) +
          ∑ j ∈ Finset.Ico 3 J, ∑ n ∈ B j, (PaperLib.Nat.primeGap n : ℝ) ^ 2 := by
    have h1 : ∑ n ∈ SY, (PaperLib.Nat.primeGap n : ℝ) ^ 2 ≤
        ∑ n ∈ S_small ∪ (Finset.Ico 3 J).biUnion B, (PaperLib.Nat.primeGap n : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ sq_nonneg _
    have h2 := finset_sum_union_le S_small ((Finset.Ico 3 J).biUnion B)
      (fun n ↦ (PaperLib.Nat.primeGap n : ℝ) ^ 2) (fun _ ↦ sq_nonneg _)
    have h3 : ∑ n ∈ (Finset.Ico 3 J).biUnion B, (PaperLib.Nat.primeGap n : ℝ) ^ 2 =
        ∑ j ∈ Finset.Ico 3 J, ∑ n ∈ B j, (PaperLib.Nat.primeGap n : ℝ) ^ 2 :=
      Finset.sum_biUnion hdisj_B
    linarith only [h1, h2, h3]
  have hsmall_bd : ∑ n ∈ S_small, (PaperLib.Nat.primeGap n : ℝ) ^ 2 ≤ 192 * Y := by
    have hcard : (S_small.card : ℝ) ≤ 3 * Y := by
      have hsub : S_small ⊆ Finset.range (⌊2 * Y⌋₊ + 1) :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hc : (S_small.card : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) + 1 := by
        exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
      have hfl : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
      linarith only [hc, hfl, hY4]
    have hterm : ∀ n ∈ S_small, (PaperLib.Nat.primeGap n : ℝ) ^ 2 ≤ 64 := fun n hn ↦ by
      have h8 : PaperLib.Nat.primeGap n < 8 := (Finset.mem_filter.mp hn).2
      have h8R : (PaperLib.Nat.primeGap n : ℝ) ≤ 8 := by exact_mod_cast h8.le
      nlinarith only [h8R, (Nat.cast_nonneg (PaperLib.Nat.primeGap n) : (0 : ℝ) ≤ _)]
    have hsum := (Finset.sum_le_sum hterm).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    nlinarith only [hsum, hcard]
  have hband_bd : ∀ j ∈ Finset.Ico 3 J,
      ∑ n ∈ B j, (PaperLib.Nat.primeGap n : ℝ) ^ 2 ≤ 512 * C_pf * Y * (Real.log Y) ^ 2 := by
    intro j hj
    have hj_mem := Finset.mem_Ico.mp hj
    set H : ℝ := ((2 ^ j : ℕ) : ℝ)
    have hH_ge8 : 8 ≤ H := by
      have : 2 ^ 3 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj_mem.1
      dsimp only [H]; exact_mod_cast this
    have hH_pos : 0 < H := by linarith only [hH_ge8]
    have hH_ub : H ≤ Y / 8 := by
      have hlt : j ≤ Nat.log 2 ⌊Y / 8⌋₊ := Nat.le_of_lt_succ hj_mem.2
      have hpow : 2 ^ j ≤ 2 ^ (Nat.log 2 ⌊Y / 8⌋₊) := Nat.pow_le_pow_right (by norm_num) hlt
      have hne0 : ⌊Y / 8⌋₊ ≠ 0 := by
        have h1 : ((1 : ℕ) : ℝ) ≤ Y / 8 := by norm_num; linarith only [hY, show (1 : ℝ) ≤ (2 : ℝ) ^ 28 / 8 by norm_num]
        have hfl1 : 1 ≤ ⌊Y / 8⌋₊ := Nat.le_floor h1
        omega
      have hle_fl : 2 ^ j ≤ ⌊Y / 8⌋₊ := hpow.trans (Nat.pow_log_le_self 2 hne0)
      have hR : H ≤ (⌊Y / 8⌋₊ : ℝ) := by dsimp only [H]; exact_mod_cast hle_fl
      exact hR.trans (Nat.floor_le (by positivity))
    set δ : ℝ := H / (8 * Y)
    have hδ_lo : 1 / Y ≤ δ := by
      rw [div_le_div_iff₀ hY_pos (by positivity)]
      nlinarith only [hH_ge8, hY_pos]
    have hδ2_lo : 1 / (2 * Y) ≤ δ :=
      (one_div_le_one_div_of_le hY_pos (by linarith only [hY_pos])).trans hδ_lo
    have hδ_hi : δ ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hH_ub, hY_pos]
    have hδ_pos : 0 < δ := by positivity
    set I : ℕ → Set ℝ := fun n ↦ Set.Ico (Nat.nth Nat.Prime n : ℝ) ((Nat.nth Nat.Prime n : ℝ) + H / 2)
    have hI_disj : Set.PairwiseDisjoint (↑(B j) : Set ℕ) I := by
      intro n₁ hn₁ n₂ hn₂ hne
      have h1_mem := (Finset.mem_filter.mp hn₁).2
      have hgap_ge : H ≤ (Nat.nth Nat.Prime (n₁ + 1) : ℝ) - (Nat.nth Nat.Prime n₁ : ℝ) := by
        have hg : H ≤ (PaperLib.Nat.primeGap n₁ : ℝ) := by dsimp only [H]; exact_mod_cast h1_mem.1
        rw [PaperLib.Nat.primeGap_def, Nat.cast_sub (PaperLib.Nat.nth_prime_le_nth_prime_succ n₁)] at hg
        exact hg
      have h2_mem := (Finset.mem_filter.mp hn₂).2
      have hgap2_ge : H ≤ (Nat.nth Nat.Prime (n₂ + 1) : ℝ) - (Nat.nth Nat.Prime n₂ : ℝ) := by
        have hg : H ≤ (PaperLib.Nat.primeGap n₂ : ℝ) := by dsimp only [H]; exact_mod_cast h2_mem.1
        rw [PaperLib.Nat.primeGap_def, Nat.cast_sub (PaperLib.Nat.nth_prime_le_nth_prime_succ n₂)] at hg
        exact hg
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle_p : Nat.nth Nat.Prime (n₁ + 1) ≤ Nat.nth Nat.Prime n₂ :=
          (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hlt
        have hle_R : (Nat.nth Nat.Prime (n₁ + 1) : ℝ) ≤ (Nat.nth Nat.Prime n₂ : ℝ) := by exact_mod_cast hle_p
        dsimp only [Function.onFun, I]
        rw [Set.Ico_disjoint_Ico]
        exact le_trans (min_le_left _ _) (le_trans (by linarith only [hgap_ge, hle_R, hH_pos]) (le_max_right _ _))
      · have hle_p : Nat.nth Nat.Prime (n₂ + 1) ≤ Nat.nth Nat.Prime n₁ :=
          (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hlt
        have hle_R : (Nat.nth Nat.Prime (n₂ + 1) : ℝ) ≤ (Nat.nth Nat.Prime n₁ : ℝ) := by exact_mod_cast hle_p
        dsimp only [Function.onFun, I]
        rw [Set.Ico_disjoint_Ico]
        exact le_trans (min_le_right _ _) (le_trans (by linarith only [hgap2_ge, hle_R, hH_pos]) (le_max_left _ _))
    set S1 : Set ℝ := {x ∈ Set.Icc Y (2 * Y) |
      ∀ p : ℕ, Nat.Prime p → ¬ (x < (p : ℝ) ∧ (p : ℝ) ≤ x + δ * x)}
    set S2 : Set ℝ := {x ∈ Set.Icc (2 * Y) (2 * (2 * Y)) |
      ∀ p : ℕ, Nat.Prime p → ¬ (x < (p : ℝ) ∧ (p : ℝ) ≤ x + δ * x)}
    have hI_sub : (⋃ n ∈ B j, I n) ⊆ S1 ∪ S2 := by
      intro x hx
      rw [Set.mem_iUnion] at hx
      rcases hx with ⟨n, hx⟩
      rw [Set.mem_iUnion] at hx
      rcases hx with ⟨hnB, hxI⟩
      have hnSY := (Finset.mem_filter.mp hnB).1
      have hpn_mem := (Finset.mem_filter.mp hnSY).2
      have hn_gap := (Finset.mem_filter.mp hnB).2
      have hnp : ∀ p : ℕ, Nat.Prime p → ¬ (x < (p : ℝ) ∧ (p : ℝ) ≤ x + δ * x) := by
        intro p hp ⟨hxp1, hxp2⟩
        have hgt_p : Nat.nth Nat.Prime n < p := by
          have hR : (Nat.nth Nat.Prime n : ℝ) < (p : ℝ) := lt_of_le_of_lt hxI.1 hxp1
          exact_mod_cast hR
        have hsucc_le : (Nat.nth Nat.Prime (n + 1) : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast nth_prime_succ_le_of_lt hp hgt_p
        have hgap_ge : H ≤ (Nat.nth Nat.Prime (n + 1) : ℝ) - (Nat.nth Nat.Prime n : ℝ) := by
          have hg : H ≤ (PaperLib.Nat.primeGap n : ℝ) := by dsimp only [H]; exact_mod_cast hn_gap.1
          rw [PaperLib.Nat.primeGap_def, Nat.cast_sub (PaperLib.Nat.nth_prime_le_nth_prime_succ n)] at hg
          exact hg
        have hx_le4Y : x ≤ 4 * Y := by linarith only [hxI.2, hpn_mem.2, hH_ub]
        have hδx_le : δ * x ≤ H / 2 := by
          calc δ * x ≤ (H / (8 * Y)) * (4 * Y) := mul_le_mul_of_nonneg_left hx_le4Y hδ_pos.le
            _ = H / 2 := by field_simp [hY_pos.ne']; ring
        linarith only [hxI.2, hxp2, hδx_le, hsucc_le, hgap_ge]
      by_cases hx2Y : x ≤ 2 * Y
      · exact Or.inl ⟨⟨hpn_mem.1.trans hxI.1, hx2Y⟩, hnp⟩
      · push Not at hx2Y
        have hx4Y : x ≤ 2 * (2 * Y) := by linarith only [hxI.2, hpn_mem.2, hH_ub]
        exact Or.inr ⟨⟨hx2Y.le, hx4Y⟩, hnp⟩
    have hvol_lhs : ENNReal.ofReal ((B j).card * (H / 2)) = volume (⋃ n ∈ B j, I n) := by
      rw [MeasureTheory.measure_biUnion_finset hI_disj (fun _ _ ↦ measurableSet_Ico)]
      have hconst : ∑ n ∈ B j, volume (I n) = ∑ _n ∈ B j, ENNReal.ofReal (H / 2) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        dsimp only [I]
        rw [Real.volume_Ico]
        congr 1; ring
      rw [hconst, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hvol_rhs : volume (S1 ∪ S2) ≤ ENNReal.ofReal (2 * C_pf * (Real.log (4 / δ)) ^ 2 / δ) := by
      have h1 := hpf Y hY4 δ hδ_lo hδ_hi
      have h2 := hpf (2 * Y) (by linarith only [hY4]) δ hδ2_lo hδ_hi
      refine (measure_union_le S1 S2).trans ((add_le_add h1 h2).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      ring
    have hcard_H : (B j).card * (H / 2) ≤ 2 * C_pf * (Real.log (4 / δ)) ^ 2 / δ := by
      have hle := hvol_lhs.le.trans ((measure_mono hI_sub).trans hvol_rhs)
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
    have hlog4δ_le : (Real.log (4 / δ)) ^ 2 ≤ 4 * (Real.log Y) ^ 2 := by
      have h4δ : 4 / δ ≤ Y ^ 2 := by
        have h1 : 4 / δ ≤ 4 * Y := by
          rw [div_le_iff₀ hδ_pos]
          have := mul_le_mul_of_nonneg_right hδ_lo (by linarith only [hY_pos] : 0 ≤ 4 * Y)
          linarith only [this, show (1 / Y) * (4 * Y) = 4 by field_simp [hY_pos.ne']]
        have h2 : 4 * Y ≤ Y ^ 2 := by nlinarith only [hY4]
        exact h1.trans h2
      have hlog1 : Real.log (4 / δ) ≤ 2 * Real.log Y := by
        calc Real.log (4 / δ) ≤ Real.log (Y ^ 2) := Real.log_le_log (by positivity) h4δ
          _ = 2 * Real.log Y := by rw [Real.log_pow, Nat.cast_ofNat]
      have hlog_nn : 0 ≤ Real.log (4 / δ) := by
        refine Real.log_nonneg ?_; rw [one_le_div hδ_pos]; linarith only [hδ_hi]
      calc (Real.log (4 / δ)) ^ 2 ≤ (2 * Real.log Y) ^ 2 := pow_le_pow_left₀ hlog_nn hlog1 2
        _ = 4 * (Real.log Y) ^ 2 := by ring
    have hcard_ub : ((B j).card : ℝ) * (4 * H ^ 2) ≤ 512 * C_pf * Y * (Real.log Y) ^ 2 := by
      have h1 : (B j).card * (H / 2) ≤ 8 * C_pf * (Real.log Y) ^ 2 / δ := by
        calc (B j).card * (H / 2) ≤ 2 * C_pf * (Real.log (4 / δ)) ^ 2 / δ := hcard_H
          _ ≤ 2 * C_pf * (4 * (Real.log Y) ^ 2) / δ := by gcongr
          _ = 8 * C_pf * (Real.log Y) ^ 2 / δ := by ring
      have h2 : ((B j).card : ℝ) * (4 * H ^ 2) = (8 * H) * ((B j).card * (H / 2)) := by ring
      have h3 : (8 * H) * (8 * C_pf * (Real.log Y) ^ 2 / δ) = 512 * C_pf * Y * (Real.log Y) ^ 2 := by
        dsimp only [δ]; field_simp [hH_pos.ne', hY_pos.ne']; ring
      rw [h2]
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq h3
    have hterm_sq : ∀ n ∈ B j, (PaperLib.Nat.primeGap n : ℝ) ^ 2 ≤ 4 * H ^ 2 := fun n hn ↦ by
      have hlt : PaperLib.Nat.primeGap n < 2 ^ (j + 1) := (Finset.mem_filter.mp hn).2.2
      have hltR : (PaperLib.Nat.primeGap n : ℝ) ≤ 2 * H := by
        have h1 : (PaperLib.Nat.primeGap n : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hlt.le
        have h2 : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * H := by
          dsimp only [H]; rw [pow_succ]; push_cast; ring
        exact h1.trans_eq h2
      nlinarith only [hltR, (Nat.cast_nonneg (PaperLib.Nat.primeGap n) : (0 : ℝ) ≤ _)]
    have hsum_sq : ∑ n ∈ B j, (PaperLib.Nat.primeGap n : ℝ) ^ 2 ≤ ((B j).card : ℝ) * (4 * H ^ 2) := by
      exact (Finset.sum_le_sum hterm_sq).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    exact hsum_sq.trans hcard_ub
  have hJ_le : ((Finset.Ico 3 J).card : ℝ) ≤ 3 * Real.log Y := by
    have hcard_le : ((Finset.Ico 3 J).card : ℝ) ≤ (J : ℝ) := by
      rw [Nat.card_Ico]; exact_mod_cast (show J - 3 ≤ J by omega)
    have hpow2 : (2 : ℝ) ^ (Nat.log 2 ⌊Y / 8⌋₊) ≤ Y := by
      by_cases hfl0 : ⌊Y / 8⌋₊ = 0
      · rw [hfl0, Nat.log_zero_right, pow_zero]; linarith only [hY4]
      · have h1 := Nat.pow_log_le_self 2 hfl0
        have h2 : (⌊Y / 8⌋₊ : ℝ) ≤ Y / 8 := Nat.floor_le (by positivity)
        have h3 : ((2 ^ Nat.log 2 ⌊Y / 8⌋₊ : ℕ) : ℝ) ≤ (⌊Y / 8⌋₊ : ℝ) := by exact_mod_cast h1
        have h4 : (2 : ℝ) ^ (Nat.log 2 ⌊Y / 8⌋₊) = ((2 ^ Nat.log 2 ⌊Y / 8⌋₊ : ℕ) : ℝ) := by push_cast; rfl
        linarith only [h2, h3, h4, hY_pos]
    have hlog2_half : 1 / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hnat_log : (Nat.log 2 ⌊Y / 8⌋₊ : ℝ) ≤ 2 * Real.log Y := by
      have h1 : (Nat.log 2 ⌊Y / 8⌋₊ : ℝ) * Real.log 2 ≤ Real.log Y := by
        have hl := Real.log_le_log (by positivity) hpow2
        rwa [Real.log_pow] at hl
      nlinarith only [h1, hlog2_half, (Nat.cast_nonneg (Nat.log 2 ⌊Y / 8⌋₊) : (0 : ℝ) ≤ _)]
    have hJ_R : (J : ℝ) = (Nat.log 2 ⌊Y / 8⌋₊ : ℝ) + 1 := by push_cast [J]; rfl
    linarith only [hcard_le, hJ_R, hnat_log, hlogY_ge1]
  have hbi_bd : ∑ j ∈ Finset.Ico 3 J, ∑ n ∈ B j, (PaperLib.Nat.primeGap n : ℝ) ^ 2 ≤
      1536 * C_pf * Y * (Real.log Y) ^ 3 := by
    have h1 := (Finset.sum_le_sum hband_bd).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have h2 : ((Finset.Ico 3 J).card : ℝ) * (512 * C_pf * Y * (Real.log Y) ^ 2) ≤
        (3 * Real.log Y) * (512 * C_pf * Y * (Real.log Y) ^ 2) :=
      mul_le_mul_of_nonneg_right hJ_le (by positivity)
    exact (h1.trans h2).trans_eq (by ring)
  have hsmall_bd2 : 192 * Y ≤ 192 * Y * (Real.log Y) ^ 3 := by
    have h1 : 1 ≤ (Real.log Y) ^ 3 := one_le_pow₀ hlogY_ge1
    nlinarith only [h1, hY_pos]
  linarith only [hsplit_sum, hsmall_bd, hbi_bd, hsmall_bd2]

/-- **Selberg's prime-gap second moment under RH**:
$\sum_{p_n \le X} (p_{n+1} - p_n)^2 \le C X (\log X)^3$ for all $X \ge 2$. -/
theorem exists_sum_primeGap_sq_le_of_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      ∑ n ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun k ↦ (Nat.nth Nat.Prime k : ℝ) ≤ X),
          (PaperLib.Nat.primeGap n : ℝ) ^ 2 ≤
        C * X * (Real.log X) ^ 3 := by
  obtain ⟨C_d, hC_d_pos, hdyadic⟩ := exists_dyadic_sum_primeGap_sq_le_of_rh hRH
  set Y₀ : ℝ := (2 : ℝ) ^ 28
  set S₀ : ℝ := ∑ n ∈ Finset.range (⌊Y₀⌋₊ + 1), (PaperLib.Nat.primeGap n : ℝ) ^ 2
  have hS₀_nn : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨4 * S₀ + 2 * C_d + 1, by positivity, fun X hX ↦ ?_⟩
  have hX_pos : 0 < X := by linarith only [hX]
  have hlogX_ge_half : 1 / 2 ≤ Real.log X := by
    have h1 : 1 / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    exact h1.trans (Real.log_le_log (by norm_num) hX)
  have htail_scale : S₀ ≤ 4 * S₀ * X * (Real.log X) ^ 3 := by
    have h1 : 1 / 4 ≤ X * (Real.log X) ^ 3 := by
      have hp : (1 / 8 : ℝ) ≤ (Real.log X) ^ 3 :=
        (by norm_num : (1 / 8 : ℝ) = (1 / 2) ^ 3) ▸ pow_le_pow_left₀ (by norm_num) hlogX_ge_half 3
      nlinarith only [hX, hp]
    nlinarith only [hS₀_nn, h1]
  set Sall : Finset ℕ := (Finset.range (⌊X⌋₊ + 1)).filter (fun k ↦ (Nat.nth Nat.Prime k : ℝ) ≤ X)
  set Stail : Finset ℕ := Sall.filter (fun k ↦ (Nat.nth Nat.Prime k : ℝ) < Y₀)
  set Sdy : Finset ℕ := Sall.filter (fun k ↦ Y₀ ≤ (Nat.nth Nat.Prime k : ℝ))
  have htail_sub : Stail ⊆ Finset.range (⌊Y₀⌋₊ + 1) := by
    intro n hn
    have hlt : (Nat.nth Nat.Prime n : ℝ) < Y₀ := (Finset.mem_filter.mp hn).2
    have hn_le : (n : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by exact_mod_cast nth_prime_le_self n
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hn_le.trans hlt.le)))
  have htail_bd : ∑ n ∈ Stail, (PaperLib.Nat.primeGap n : ℝ) ^ 2 ≤ S₀ :=
    Finset.sum_le_sum_of_subset_of_nonneg htail_sub fun _ _ _ ↦ sq_nonneg _
  by_cases hXY₀ : X < Y₀
  · have hSall_eq : Sall = Stail := by
      ext n
      simp only [Stail, Sall, Finset.mem_filter]
      constructor
      · intro h; exact ⟨h, lt_of_le_of_lt h.2 hXY₀⟩
      · intro h; exact h.1
    rw [hSall_eq]
    have h1 := htail_bd.trans htail_scale
    have hrest : 0 ≤ (2 * C_d + 1) * X * (Real.log X) ^ 3 := by
      have : 0 ≤ Real.log X := by linarith only [hlogX_ge_half]
      positivity
    linarith only [h1, hrest,
      show (4 * S₀ + 2 * C_d + 1) * X * (Real.log X) ^ 3 =
        4 * S₀ * X * (Real.log X) ^ 3 + (2 * C_d + 1) * X * (Real.log X) ^ 3 by ring]
  · push Not at hXY₀
    set K : ℕ := Nat.log 2 ⌊X / Y₀⌋₊ + 1
    set Yk : ℕ → ℝ := fun k ↦ Y₀ * ((2 ^ k : ℕ) : ℝ)
    set Shell : ℕ → Finset ℕ := fun k ↦
      (Finset.range (⌊2 * Yk k⌋₊ + 1)).filter
        (fun n ↦ Yk k ≤ (Nat.nth Nat.Prime n : ℝ) ∧ (Nat.nth Nat.Prime n : ℝ) ≤ 2 * Yk k)
    have hY₀_pos : 0 < Y₀ := by positivity
    have hdy_sub : Sdy ⊆ (Finset.range K).biUnion Shell := by
      intro n hn
      have hn_all := (Finset.mem_filter.mp hn).1
      have hn_X : (Nat.nth Nat.Prime n : ℝ) ≤ X := (Finset.mem_filter.mp hn_all).2
      have hn_Y₀ : Y₀ ≤ (Nat.nth Nat.Prime n : ℝ) := (Finset.mem_filter.mp hn).2
      set k : ℕ := Nat.log 2 ⌊(Nat.nth Nat.Prime n : ℝ) / Y₀⌋₊
      have hdiv_ge1 : ((1 : ℕ) : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) / Y₀ := by
        simpa only [Nat.cast_one] using (one_le_div hY₀_pos).mpr hn_Y₀
      have hfl_ne0 : ⌊(Nat.nth Nat.Prime n : ℝ) / Y₀⌋₊ ≠ 0 := by
        have := Nat.le_floor hdiv_ge1; omega
      refine Finset.mem_biUnion.mpr ⟨k, ?_, ?_⟩
      · have hle_fl : ⌊(Nat.nth Nat.Prime n : ℝ) / Y₀⌋₊ ≤ ⌊X / Y₀⌋₊ :=
          Nat.floor_mono (div_le_div_of_nonneg_right hn_X hY₀_pos.le)
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hle_fl))
      · have hpow_le : ((2 ^ k : ℕ) : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) / Y₀ := by
          have h1 : ((2 ^ k : ℕ) : ℝ) ≤ (⌊(Nat.nth Nat.Prime n : ℝ) / Y₀⌋₊ : ℝ) := by
            exact_mod_cast Nat.pow_log_le_self 2 hfl_ne0
          have h2 : (⌊(Nat.nth Nat.Prime n : ℝ) / Y₀⌋₊ : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) / Y₀ :=
            Nat.floor_le (by positivity)
          exact h1.trans h2
        have hlt_pow : (Nat.nth Nat.Prime n : ℝ) / Y₀ < ((2 ^ (k + 1) : ℕ) : ℝ) := by
          have h1 : ⌊(Nat.nth Nat.Prime n : ℝ) / Y₀⌋₊ < 2 ^ (k + 1) :=
            Nat.lt_pow_succ_log_self (by norm_num) _
          have h2 := (Nat.floor_lt (by positivity : 0 ≤ (Nat.nth Nat.Prime n : ℝ) / Y₀)).mp h1
          exact h2
        have hlo : Yk k ≤ (Nat.nth Nat.Prime n : ℝ) := by
          dsimp only [Yk]; rw [← le_div_iff₀' hY₀_pos]; exact hpow_le
        have hhi : (Nat.nth Nat.Prime n : ℝ) ≤ 2 * Yk k := by
          have h1 : (Nat.nth Nat.Prime n : ℝ) / Y₀ ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
            have h2 : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
              rw [pow_succ]; push_cast; ring
            linarith only [hlt_pow, h2]
          dsimp only [Yk]; rw [div_le_iff₀ hY₀_pos] at h1; linarith only [h1]
        have hn_rng : n ∈ Finset.range (⌊2 * Yk k⌋₊ + 1) := by
          have hn_le : (n : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by exact_mod_cast nth_prime_le_self n
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hn_le.trans hhi)))
        exact Finset.mem_filter.mpr ⟨hn_rng, hlo, hhi⟩
    have hdy_bd : ∑ n ∈ Sdy, (PaperLib.Nat.primeGap n : ℝ) ^ 2 ≤ 2 * C_d * X * (Real.log X) ^ 3 := by
      have h1 : ∑ n ∈ Sdy, (PaperLib.Nat.primeGap n : ℝ) ^ 2 ≤
          ∑ n ∈ (Finset.range K).biUnion Shell, (PaperLib.Nat.primeGap n : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hdy_sub fun _ _ _ ↦ sq_nonneg _
      have h2 := finset_sum_biUnion_le (Finset.range K) Shell
        (fun n ↦ (PaperLib.Nat.primeGap n : ℝ) ^ 2) (fun _ ↦ sq_nonneg _)
      have hshell_bd : ∀ k ∈ Finset.range K,
          ∑ n ∈ Shell k, (PaperLib.Nat.primeGap n : ℝ) ^ 2 ≤
            C_d * Yk k * (Real.log X) ^ 3 := fun k hk ↦ by
        have hk_lt : k ≤ Nat.log 2 ⌊X / Y₀⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hYk_ge : Y₀ ≤ Yk k := by
          dsimp only [Yk]
          have h1p : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
          exact le_mul_of_one_le_right hY₀_pos.le h1p
        have hYk_le_X : Yk k ≤ X := by
          have hfl_ne0 : ⌊X / Y₀⌋₊ ≠ 0 := by
            have hfl1 : 1 ≤ ⌊X / Y₀⌋₊ := Nat.le_floor
              (show ((1 : ℕ) : ℝ) ≤ X / Y₀ by simpa only [Nat.cast_one] using (one_le_div hY₀_pos).mpr hXY₀)
            omega
          have hpow : 2 ^ k ≤ ⌊X / Y₀⌋₊ :=
            (Nat.pow_le_pow_right (by norm_num) hk_lt).trans (Nat.pow_log_le_self 2 hfl_ne0)
          have hpowR : ((2 ^ k : ℕ) : ℝ) ≤ X / Y₀ :=
            (Nat.cast_le (α := ℝ).mpr hpow).trans (Nat.floor_le (by positivity))
          dsimp only [Yk]; rw [← le_div_iff₀' hY₀_pos]; exact hpowR
        have hlogYk_nn : 0 ≤ Real.log (Yk k) :=
          Real.log_nonneg (by linarith only [hYk_ge, show (1 : ℝ) ≤ (2 : ℝ) ^ 28 by norm_num])
        have hlog_cube : (Real.log (Yk k)) ^ 3 ≤ (Real.log X) ^ 3 :=
          pow_le_pow_left₀ hlogYk_nn (Real.log_le_log (by positivity) hYk_le_X) 3
        have hdyk := hdyadic (Yk k) hYk_ge
        calc ∑ n ∈ Shell k, (PaperLib.Nat.primeGap n : ℝ) ^ 2
            ≤ C_d * Yk k * (Real.log (Yk k)) ^ 3 := hdyk
          _ ≤ C_d * Yk k * (Real.log X) ^ 3 := by gcongr
      have hsum_sh := Finset.sum_le_sum hshell_bd
      have hYk_sum : ∑ k ∈ Finset.range K, C_d * Yk k * (Real.log X) ^ 3 ≤
          2 * C_d * X * (Real.log X) ^ 3 := by
        have hrew : (fun k : ℕ ↦ C_d * Yk k * (Real.log X) ^ 3) =
            fun k : ℕ ↦ (C_d * Y₀ * (Real.log X) ^ 3) * (2 : ℝ) ^ k := by
          ext k; dsimp only [Yk]; push_cast; ring
        rw [hrew, ← Finset.mul_sum]
        have hfl_ne0 : ⌊X / Y₀⌋₊ ≠ 0 := by
          have hfl1 : 1 ≤ ⌊X / Y₀⌋₊ := Nat.le_floor
            (show ((1 : ℕ) : ℝ) ≤ X / Y₀ by simpa only [Nat.cast_one] using (one_le_div hY₀_pos).mpr hXY₀)
          omega
        have h2K : (2 : ℝ) ^ K ≤ 2 * (X / Y₀) := by
          have h1 : (2 : ℝ) ^ (Nat.log 2 ⌊X / Y₀⌋₊) ≤ X / Y₀ := by
            have hle1 : ((2 ^ Nat.log 2 ⌊X / Y₀⌋₊ : ℕ) : ℝ) ≤ (⌊X / Y₀⌋₊ : ℝ) :=
              Nat.cast_le.mpr (Nat.pow_log_le_self 2 hfl_ne0)
            have hle2 : (⌊X / Y₀⌋₊ : ℝ) ≤ X / Y₀ := Nat.floor_le (by positivity)
            push_cast at hle1; exact hle1.trans hle2
          calc (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (Nat.log 2 ⌊X / Y₀⌋₊) := by
                dsimp only [K]; rw [pow_succ']
            _ ≤ 2 * (X / Y₀) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        have hgeom := (sum_two_pow_le K).trans h2K
        have hfac_nn : 0 ≤ C_d * Y₀ * (Real.log X) ^ 3 := by
          have : 0 ≤ Real.log X := by linarith only [hlogX_ge_half]
          positivity
        have hm := mul_le_mul_of_nonneg_left hgeom hfac_nn
        refine hm.trans_eq ?_
        field_simp [hY₀_pos.ne']
      exact h1.trans (h2.trans (hsum_sh.trans hYk_sum))
    have hSall_sub : Sall ⊆ Stail ∪ Sdy := by
      intro n hn
      by_cases hlt : (Nat.nth Nat.Prime n : ℝ) < Y₀
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, not_lt.mp hlt⟩)
    have hsplit_all : ∑ n ∈ Sall, (PaperLib.Nat.primeGap n : ℝ) ^ 2 ≤
        (∑ n ∈ Stail, (PaperLib.Nat.primeGap n : ℝ) ^ 2) +
          ∑ n ∈ Sdy, (PaperLib.Nat.primeGap n : ℝ) ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hSall_sub fun _ _ _ ↦ sq_nonneg _).trans
        (finset_sum_union_le Stail Sdy _ (fun _ ↦ sq_nonneg _))
    have h1 := htail_bd.trans htail_scale
    have hrest : 0 ≤ X * (Real.log X) ^ 3 := by
      have : 0 ≤ Real.log X := by linarith only [hlogX_ge_half]
      positivity
    linarith only [hsplit_all, h1, hdy_bd, hrest,
      show (4 * S₀ + 2 * C_d + 1) * X * (Real.log X) ^ 3 =
        4 * S₀ * X * (Real.log X) ^ 3 + 2 * C_d * X * (Real.log X) ^ 3 + X * (Real.log X) ^ 3 by ring]

/-- **Cramér's (1921) weighted prime-gap second moment under RH**:
$\sum_{p_n \le X} (p_{n+1} - p_n)^2 / p_n \le C (\log X)^4$ for all $X \ge 2$. -/
theorem exists_sum_primeGap_sq_div_prime_le_of_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      ∑ n ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun k ↦ (Nat.nth Nat.Prime k : ℝ) ≤ X),
          (PaperLib.Nat.primeGap n : ℝ) ^ 2 / (Nat.nth Nat.Prime n : ℝ) ≤
        C * (Real.log X) ^ 4 := by
  obtain ⟨C_d, hC_d_pos, hdyadic⟩ := exists_dyadic_sum_primeGap_sq_le_of_rh hRH
  set Y₀ : ℝ := (2 : ℝ) ^ 28
  set S₀' : ℝ := ∑ n ∈ Finset.range (⌊Y₀⌋₊ + 1),
    (PaperLib.Nat.primeGap n : ℝ) ^ 2 / (Nat.nth Nat.Prime n : ℝ)
  have hterm_nn : ∀ n : ℕ, 0 ≤ (PaperLib.Nat.primeGap n : ℝ) ^ 2 / (Nat.nth Nat.Prime n : ℝ) :=
    fun n ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hS₀_nn : 0 ≤ S₀' := Finset.sum_nonneg fun n _ ↦ hterm_nn n
  refine ⟨16 * S₀' + 4 * C_d + 1, by positivity, fun X hX ↦ ?_⟩
  have hX_pos : 0 < X := by linarith only [hX]
  have hlogX_ge_half : 1 / 2 ≤ Real.log X := by
    have h1 : 1 / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    exact h1.trans (Real.log_le_log (by norm_num) hX)
  have htail_scale : S₀' ≤ 16 * S₀' * (Real.log X) ^ 4 := by
    have h1 : (1 / 16 : ℝ) ≤ (Real.log X) ^ 4 :=
      (by norm_num : (1 / 16 : ℝ) = (1 / 2) ^ 4) ▸ pow_le_pow_left₀ (by norm_num) hlogX_ge_half 4
    nlinarith only [hS₀_nn, h1]
  set Sall : Finset ℕ := (Finset.range (⌊X⌋₊ + 1)).filter (fun k ↦ (Nat.nth Nat.Prime k : ℝ) ≤ X)
  set Stail : Finset ℕ := Sall.filter (fun k ↦ (Nat.nth Nat.Prime k : ℝ) < Y₀)
  set Sdy : Finset ℕ := Sall.filter (fun k ↦ Y₀ ≤ (Nat.nth Nat.Prime k : ℝ))
  have htail_sub : Stail ⊆ Finset.range (⌊Y₀⌋₊ + 1) := by
    intro n hn
    have hlt : (Nat.nth Nat.Prime n : ℝ) < Y₀ := (Finset.mem_filter.mp hn).2
    have hn_le : (n : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by exact_mod_cast nth_prime_le_self n
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hn_le.trans hlt.le)))
  have htail_bd :
      ∑ n ∈ Stail, (PaperLib.Nat.primeGap n : ℝ) ^ 2 / (Nat.nth Nat.Prime n : ℝ) ≤ S₀' :=
    Finset.sum_le_sum_of_subset_of_nonneg htail_sub fun n _ _ ↦ hterm_nn n
  by_cases hXY₀ : X < Y₀
  · have hSall_eq : Sall = Stail := by
      ext n
      simp only [Stail, Sall, Finset.mem_filter]
      constructor
      · intro h; exact ⟨h, lt_of_le_of_lt h.2 hXY₀⟩
      · intro h; exact h.1
    rw [hSall_eq]
    have h1 := htail_bd.trans htail_scale
    have hrest : 0 ≤ (4 * C_d + 1) * (Real.log X) ^ 4 := by positivity
    linarith only [h1, hrest,
      show (16 * S₀' + 4 * C_d + 1) * (Real.log X) ^ 4 =
        16 * S₀' * (Real.log X) ^ 4 + (4 * C_d + 1) * (Real.log X) ^ 4 by ring]
  · push Not at hXY₀
    set K : ℕ := Nat.log 2 ⌊X / Y₀⌋₊ + 1
    set Yk : ℕ → ℝ := fun k ↦ Y₀ * ((2 ^ k : ℕ) : ℝ)
    set Shell : ℕ → Finset ℕ := fun k ↦
      (Finset.range (⌊2 * Yk k⌋₊ + 1)).filter
        (fun n ↦ Yk k ≤ (Nat.nth Nat.Prime n : ℝ) ∧ (Nat.nth Nat.Prime n : ℝ) ≤ 2 * Yk k)
    have hY₀_pos : 0 < Y₀ := by positivity
    have hdy_sub : Sdy ⊆ (Finset.range K).biUnion Shell := by
      intro n hn
      have hn_all := (Finset.mem_filter.mp hn).1
      have hn_X : (Nat.nth Nat.Prime n : ℝ) ≤ X := (Finset.mem_filter.mp hn_all).2
      have hn_Y₀ : Y₀ ≤ (Nat.nth Nat.Prime n : ℝ) := (Finset.mem_filter.mp hn).2
      set k : ℕ := Nat.log 2 ⌊(Nat.nth Nat.Prime n : ℝ) / Y₀⌋₊
      have hdiv_ge1 : ((1 : ℕ) : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) / Y₀ := by
        simpa only [Nat.cast_one] using (one_le_div hY₀_pos).mpr hn_Y₀
      have hfl_ne0 : ⌊(Nat.nth Nat.Prime n : ℝ) / Y₀⌋₊ ≠ 0 := by
        have := Nat.le_floor hdiv_ge1; omega
      refine Finset.mem_biUnion.mpr ⟨k, ?_, ?_⟩
      · have hle_fl : ⌊(Nat.nth Nat.Prime n : ℝ) / Y₀⌋₊ ≤ ⌊X / Y₀⌋₊ :=
          Nat.floor_mono (div_le_div_of_nonneg_right hn_X hY₀_pos.le)
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hle_fl))
      · have hpow_le : ((2 ^ k : ℕ) : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) / Y₀ := by
          have h1 : ((2 ^ k : ℕ) : ℝ) ≤ (⌊(Nat.nth Nat.Prime n : ℝ) / Y₀⌋₊ : ℝ) := by
            exact_mod_cast Nat.pow_log_le_self 2 hfl_ne0
          have h2 : (⌊(Nat.nth Nat.Prime n : ℝ) / Y₀⌋₊ : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) / Y₀ :=
            Nat.floor_le (by positivity)
          exact h1.trans h2
        have hlt_pow : (Nat.nth Nat.Prime n : ℝ) / Y₀ < ((2 ^ (k + 1) : ℕ) : ℝ) := by
          have h1 : ⌊(Nat.nth Nat.Prime n : ℝ) / Y₀⌋₊ < 2 ^ (k + 1) :=
            Nat.lt_pow_succ_log_self (by norm_num) _
          exact (Nat.floor_lt (by positivity : 0 ≤ (Nat.nth Nat.Prime n : ℝ) / Y₀)).mp h1
        have hlo : Yk k ≤ (Nat.nth Nat.Prime n : ℝ) := by
          dsimp only [Yk]; rw [← le_div_iff₀' hY₀_pos]; exact hpow_le
        have hhi : (Nat.nth Nat.Prime n : ℝ) ≤ 2 * Yk k := by
          have h1 : (Nat.nth Nat.Prime n : ℝ) / Y₀ ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
            have h2 : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
              rw [pow_succ]; push_cast; ring
            linarith only [hlt_pow, h2]
          dsimp only [Yk]; rw [div_le_iff₀ hY₀_pos] at h1; linarith only [h1]
        have hn_rng : n ∈ Finset.range (⌊2 * Yk k⌋₊ + 1) := by
          have hn_le : (n : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by exact_mod_cast nth_prime_le_self n
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hn_le.trans hhi)))
        exact Finset.mem_filter.mpr ⟨hn_rng, hlo, hhi⟩
    have hshell_bd : ∀ k ∈ Finset.range K,
        ∑ n ∈ Shell k, (PaperLib.Nat.primeGap n : ℝ) ^ 2 / (Nat.nth Nat.Prime n : ℝ) ≤
          C_d * (Real.log X) ^ 3 := fun k hk ↦ by
      have hk_lt : k ≤ Nat.log 2 ⌊X / Y₀⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hYk_ge : Y₀ ≤ Yk k := by
        dsimp only [Yk]
        have h1p : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
        exact le_mul_of_one_le_right hY₀_pos.le h1p
      have hYk_pos : 0 < Yk k := hY₀_pos.trans_le hYk_ge
      have hYk_le_X : Yk k ≤ X := by
        have hfl_ne0 : ⌊X / Y₀⌋₊ ≠ 0 := by
          have hfl1 : 1 ≤ ⌊X / Y₀⌋₊ := Nat.le_floor
            (show ((1 : ℕ) : ℝ) ≤ X / Y₀ by simpa only [Nat.cast_one] using (one_le_div hY₀_pos).mpr hXY₀)
          omega
        have hpow : 2 ^ k ≤ ⌊X / Y₀⌋₊ :=
          (Nat.pow_le_pow_right (by norm_num) hk_lt).trans (Nat.pow_log_le_self 2 hfl_ne0)
        have hpowR : ((2 ^ k : ℕ) : ℝ) ≤ X / Y₀ :=
          (Nat.cast_le (α := ℝ).mpr hpow).trans (Nat.floor_le (by positivity))
        dsimp only [Yk]; rw [← le_div_iff₀' hY₀_pos]; exact hpowR
      have hterm_le : ∀ n ∈ Shell k,
          (PaperLib.Nat.primeGap n : ℝ) ^ 2 / (Nat.nth Nat.Prime n : ℝ) ≤
            (1 / Yk k) * (PaperLib.Nat.primeGap n : ℝ) ^ 2 := fun n hn ↦ by
        have hpn_ge : Yk k ≤ (Nat.nth Nat.Prime n : ℝ) := (Finset.mem_filter.mp hn).2.1
        have hinv : 1 / (Nat.nth Nat.Prime n : ℝ) ≤ 1 / Yk k :=
          one_div_le_one_div_of_le hYk_pos hpn_ge
        rw [div_eq_mul_one_div, mul_comm (1 / Yk k)]
        exact mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
      have hsum1 := (Finset.sum_le_sum hterm_le).trans_eq (Finset.mul_sum _ _ _).symm
      have hdyk := hdyadic (Yk k) hYk_ge
      have hlogYk_nn : 0 ≤ Real.log (Yk k) :=
        Real.log_nonneg (by linarith only [hYk_ge, show (1 : ℝ) ≤ (2 : ℝ) ^ 28 by norm_num])
      have hlog_cube : (Real.log (Yk k)) ^ 3 ≤ (Real.log X) ^ 3 :=
        pow_le_pow_left₀ hlogYk_nn (Real.log_le_log hYk_pos hYk_le_X) 3
      calc ∑ n ∈ Shell k, (PaperLib.Nat.primeGap n : ℝ) ^ 2 / (Nat.nth Nat.Prime n : ℝ)
          ≤ (1 / Yk k) * ∑ n ∈ Shell k, (PaperLib.Nat.primeGap n : ℝ) ^ 2 := hsum1
        _ ≤ (1 / Yk k) * (C_d * Yk k * (Real.log (Yk k)) ^ 3) :=
            mul_le_mul_of_nonneg_left hdyk (by positivity)
        _ = C_d * (Real.log (Yk k)) ^ 3 := by field_simp [hYk_pos.ne']
        _ ≤ C_d * (Real.log X) ^ 3 := by gcongr
    have hK_le : (K : ℝ) ≤ 4 * Real.log X := by
      have hfl_ne0 : ⌊X / Y₀⌋₊ ≠ 0 := by
        have hfl1 : 1 ≤ ⌊X / Y₀⌋₊ := Nat.le_floor
          (show ((1 : ℕ) : ℝ) ≤ X / Y₀ by simpa only [Nat.cast_one] using (one_le_div hY₀_pos).mpr hXY₀)
        omega
      have hpow_le : (2 : ℝ) ^ (Nat.log 2 ⌊X / Y₀⌋₊) ≤ X := by
        have h1 : ((2 ^ Nat.log 2 ⌊X / Y₀⌋₊ : ℕ) : ℝ) ≤ (⌊X / Y₀⌋₊ : ℝ) :=
          Nat.cast_le.mpr (Nat.pow_log_le_self 2 hfl_ne0)
        have h2 : (⌊X / Y₀⌋₊ : ℝ) ≤ X / Y₀ := Nat.floor_le (by positivity)
        have h3 : X / Y₀ ≤ X := div_le_self hX_pos.le (by linarith only [show (1 : ℝ) ≤ Y₀ by dsimp only [Y₀]; norm_num])
        push_cast at h1; exact h1.trans (h2.trans h3)
      have hlog2_half : 1 / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hnat_log : (Nat.log 2 ⌊X / Y₀⌋₊ : ℝ) ≤ 2 * Real.log X := by
        have h1 : (Nat.log 2 ⌊X / Y₀⌋₊ : ℝ) * Real.log 2 ≤ Real.log X := by
          have hl := Real.log_le_log (by positivity) hpow_le
          rwa [Real.log_pow] at hl
        nlinarith only [h1, hlog2_half, (Nat.cast_nonneg (Nat.log 2 ⌊X / Y₀⌋₊) : (0 : ℝ) ≤ _)]
      have hlogY₀_ge1 : 1 ≤ Real.log Y₀ := by
        have he : Real.exp 1 ≤ Y₀ := by
          have he3 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
          dsimp only [Y₀]; linarith only [he3, show (3 : ℝ) ≤ (2 : ℝ) ^ 28 by norm_num]
        exact (Real.le_log_iff_exp_le hY₀_pos).mpr he
      have hlogX_ge1 : 1 ≤ Real.log X :=
        hlogY₀_ge1.trans (Real.log_le_log hY₀_pos hXY₀)
      have hK_R : (K : ℝ) = (Nat.log 2 ⌊X / Y₀⌋₊ : ℝ) + 1 := by push_cast [K]; rfl
      linarith only [hK_R, hnat_log, hlogX_ge1]
    have hdy_bd :
        ∑ n ∈ Sdy, (PaperLib.Nat.primeGap n : ℝ) ^ 2 / (Nat.nth Nat.Prime n : ℝ) ≤
          4 * C_d * (Real.log X) ^ 4 := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hdy_sub fun n _ _ ↦ hterm_nn n
      have h2 := finset_sum_biUnion_le (Finset.range K) Shell
        (fun n ↦ (PaperLib.Nat.primeGap n : ℝ) ^ 2 / (Nat.nth Nat.Prime n : ℝ)) hterm_nn
      have h3 := (Finset.sum_le_sum hshell_bd).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      have h4 : (K : ℝ) * (C_d * (Real.log X) ^ 3) ≤ (4 * Real.log X) * (C_d * (Real.log X) ^ 3) :=
        mul_le_mul_of_nonneg_right hK_le (by positivity)
      exact (h1.trans (h2.trans (h3.trans h4))).trans_eq (by ring)
    have hSall_sub : Sall ⊆ Stail ∪ Sdy := by
      intro n hn
      by_cases hlt : (Nat.nth Nat.Prime n : ℝ) < Y₀
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, not_lt.mp hlt⟩)
    have hsplit_all :
        ∑ n ∈ Sall, (PaperLib.Nat.primeGap n : ℝ) ^ 2 / (Nat.nth Nat.Prime n : ℝ) ≤
          (∑ n ∈ Stail, (PaperLib.Nat.primeGap n : ℝ) ^ 2 / (Nat.nth Nat.Prime n : ℝ)) +
            ∑ n ∈ Sdy, (PaperLib.Nat.primeGap n : ℝ) ^ 2 / (Nat.nth Nat.Prime n : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hSall_sub fun n _ _ ↦ hterm_nn n).trans
        (finset_sum_union_le Stail Sdy _ hterm_nn)
    have h1 := htail_bd.trans htail_scale
    have hrest : 0 ≤ (Real.log X) ^ 4 := by positivity
    linarith only [hsplit_all, h1, hdy_bd, hrest,
      show (16 * S₀' + 4 * C_d + 1) * (Real.log X) ^ 4 =
        16 * S₀' * (Real.log X) ^ 4 + 4 * C_d * (Real.log X) ^ 4 + (Real.log X) ^ 4 by ring]

end

end MathPapers.CramerPrimeGaps
