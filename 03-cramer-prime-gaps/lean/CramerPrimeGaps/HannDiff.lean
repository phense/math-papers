module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HannContourShift
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HannPerronKernel
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroCount
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSums
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import PaperLib.NumberTheory.RiemannHypothesis.Generalized

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaGrowthBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Contour.Residue.LogDeriv

/-!
# Hann-Smoothed Difference Explicit Formula and Refined Left-Line Bound

This module develops the short-interval difference form of PaperLib's Hann-smoothed explicit
formula for Chebyshev's `ψ`, strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Refined left-line contour bound (`hannLeftLineBoundSharp`)**: eliminates the `1 / L` tail
   artifact from `ExplicitPrimeAbundancy.hannLeftLineBound` using
   `log (|t| + 2) + 28 ≤ ((log (A + 2) + 28) / A) * |t|` for `|t| > A = 4π / L`.
2. **Smoothed Chebyshev difference (`hannPsi`) and transfer inequalities**:
   `hannPsi_le_psi`, `psi_le_hannPsi_mul_exp`, and `hannPsi_mono`.
3. **Unconditional Hann difference explicit formula**:
   - `hann_diff_explicit_formula_tendsto`: exact convergence of the finite-strip zero sum
     `∑_{|Im ρ| ≤ T_k} m_ρ (x₂^ρ - x₁^ρ) Φ_L(ρ) / ρ` along any pigeonhole sequence `T_k` (canceling
     `ζ'/ζ(0)` algebraically);
   - `hann_diff_explicit_formula_abs_le`: pointwise bound
     `|(hannPsi L x₂ - hannPsi L x₁) - (x₂ - x₁) * Re Φ_L(1)| ≤ E_sharp(L, x₁) + E_sharp(L, x₂) + 2B`.
4. **Integral cancellation and RH three-band zero-sum bound**:
   - `norm_cpow_sub_cpow_div_le`: `‖(x₂^ρ - x₁^ρ) / ρ‖ ≤ (x₂ - x₁) / √x₁` for `Re ρ = 1/2`;
   - `zetaZeroDiffSum_le_three_bands_of_rh`: three-band decomposition splitting at heights
     `Y₁` and `Y₂ > 2π / L` under `RiemannHypothesis`.
-/

@[expose] public section

open Complex Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate ArithmeticFunction.vonMangoldt

namespace MathPapers.CramerPrimeGaps

/-! ### 1. Refined Left-Line Bound and Smoothed Chebyshev `ψ` -/

/-- Refined explicit upper bound on `‖(1 / (2π)) * ∫_ℝ hannIntegrand L x (-1/2 + i t) dt‖`
eliminating the `1 / L` tail artifact. -/
noncomputable def hannLeftLineBoundSharp (L x : ℝ) : ℝ :=
  x ^ (-(1 / 2 : ℝ)) *
    (40 + (Real.log (4 * Real.pi / L + 2) + 28) * (Real.log (4 * Real.pi / L) + 1))

theorem hannLeftLineBoundSharp_eq (L x : ℝ) :
    hannLeftLineBoundSharp L x =
      x ^ (-(1 / 2 : ℝ)) *
        (40 + (Real.log (4 * Real.pi / L + 2) + 28) * (Real.log (4 * Real.pi / L) + 1)) :=
  rfl

/-- Hann-smoothed average of Chebyshev's `ψ`:
`hannPsi L x = ∫_0^L ψ(x e^{-u}) φ_L(u) du`. -/
noncomputable def hannPsi (L x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..L, Chebyshev.psi (x * Real.exp (-u)) * ExplicitPrimeAbundancy.hannWeight L u

theorem hannPsi_def (L x : ℝ) :
    hannPsi L x =
      ∫ u in (0 : ℝ)..L, Chebyshev.psi (x * Real.exp (-u)) * ExplicitPrimeAbundancy.hannWeight L u :=
  rfl

theorem hannPsi_le_psi {L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    hannPsi L x ≤ Chebyshev.psi x :=
  ExplicitPrimeAbundancy.hann_chebyshevPsi_le hL hx

theorem psi_le_hannPsi_mul_exp {L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    Chebyshev.psi x ≤ hannPsi L (x * Real.exp L) := by
  have hy_pos : 0 < x * Real.exp L := mul_pos hx (Real.exp_pos L)
  rw [hannPsi_def, ExplicitPrimeAbundancy.hann_chebyshevPsi_eq_sum hL hy_pos,
    Chebyshev.psi_eq_sum_Icc, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le ⌊x⌋₊),
    ArithmeticFunction.map_zero, zero_add]
  have hfl_le : ⌊x⌋₊ ≤ ⌊x * Real.exp L⌋₊ :=
    Nat.floor_mono (le_mul_of_one_le_right hx.le (Real.one_le_exp hL.le))
  have hsub : Finset.Ioc 0 ⌊x⌋₊ ⊆ Finset.Ioc 0 ⌊x * Real.exp L⌋₊ :=
    Finset.Ioc_subset_Ioc_right hfl_le
  have hnonneg : ∀ n ∈ Finset.Ioc 0 ⌊x * Real.exp L⌋₊,
      n ∉ Finset.Ioc 0 ⌊x⌋₊ →
      0 ≤ Λ n * ExplicitPrimeAbundancy.hannRamp L (Real.log (x * Real.exp L / (n : ℝ))) :=
    fun n _ _ ↦ mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (ExplicitPrimeAbundancy.hannRamp_nonneg hL)
  refine (Finset.sum_le_sum (fun n hn ↦ ?_)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg)
  rw [Finset.mem_Ioc] at hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn.1
  have hn_le_x : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp hn.2
  have hlog_ge : L ≤ Real.log (x * Real.exp L / (n : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (x / (n : ℝ)) := Real.log_nonneg ((one_le_div hn_pos).mpr hn_le_x)
    have hrew : x * Real.exp L / (n : ℝ) = (x / (n : ℝ)) * Real.exp L := by ring
    rw [hrew, Real.log_mul (by positivity) (Real.exp_pos L).ne', Real.log_exp]
    linarith
  rw [ExplicitPrimeAbundancy.hannRamp_of_ge hL hlog_ge, mul_one]

theorem hannPsi_mono {L : ℝ} (hL : 0 < L) : MonotoneOn (hannPsi L) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ioi] at hx hy
  rw [hannPsi_def, hannPsi_def]
  have hint : ∀ z : ℝ, 0 < z →
      IntervalIntegrable
        (fun u : ℝ ↦ Chebyshev.psi (z * Real.exp (-u)) * ExplicitPrimeAbundancy.hannWeight L u)
        volume 0 L := by
    intro z hz
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    have hanti : Antitone (fun u : ℝ ↦ Chebyshev.psi (z * Real.exp (-u))) := by
      intro u₁ u₂ hu
      exact Chebyshev.psi_mono (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hu)) hz.le)
    have hmeas : Measurable
        (fun u : ℝ ↦ Chebyshev.psi (z * Real.exp (-u)) * ExplicitPrimeAbundancy.hannWeight L u) :=
      hanti.measurable.mul (ExplicitPrimeAbundancy.continuous_hannWeight L).measurable
    have hdom : IntegrableOn (fun _ : ℝ ↦ Chebyshev.psi z * (2 / L)) (Set.Ioc 0 L) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hpsi_nn : 0 ≤ Chebyshev.psi (z * Real.exp (-u)) := Chebyshev.psi_nonneg _
    have hw_nn : 0 ≤ ExplicitPrimeAbundancy.hannWeight L u :=
      ExplicitPrimeAbundancy.hannWeight_nonneg hL u
    have hpsi_le : Chebyshev.psi (z * Real.exp (-u)) ≤ Chebyshev.psi z := by
      refine Chebyshev.psi_mono ?_
      exact mul_le_of_le_one_right hz.le (Real.exp_le_one_iff.mpr (by linarith [hu.1]))
    have hw_le : ExplicitPrimeAbundancy.hannWeight L u ≤ 2 / L :=
      ExplicitPrimeAbundancy.hannWeight_le hL u
    rw [Real.norm_of_nonneg (mul_nonneg hpsi_nn hw_nn)]
    exact mul_le_mul hpsi_le hw_le hw_nn (Chebyshev.psi_nonneg z)
  refine intervalIntegral.integral_mono_on hL.le (hint x hx) (hint y hy) fun u _ ↦ ?_
  have hpsi_le : Chebyshev.psi (x * Real.exp (-u)) ≤ Chebyshev.psi (y * Real.exp (-u)) :=
    Chebyshev.psi_mono (mul_le_mul_of_nonneg_right hxy (Real.exp_pos (-u)).le)
  exact mul_le_mul_of_nonneg_right hpsi_le (ExplicitPrimeAbundancy.hannWeight_nonneg hL u)

/-- Upper-half-plane difference zero sum up to height `T` for the Hann-smoothed explicit formula. -/
noncomputable def zetaZeroDiffSum (L x₁ x₂ T : ℝ) : ℝ :=
  ∑ᶠ ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then
    (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
      ‖((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) / ρ‖ *
      ‖ExplicitPrimeAbundancy.hannLaplace L ρ‖
  else 0

theorem zetaZeroDiffSum_eq (L x₁ x₂ T : ℝ) :
    zetaZeroDiffSum L x₁ x₂ T =
      ∑ᶠ ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
          ‖((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) / ρ‖ *
          ‖ExplicitPrimeAbundancy.hannLaplace L ρ‖
      else 0 :=
  rfl

/-! ### 2. Integrability on `Re s = 2` and Refined Left-Line Bound on `Re s = -1/2` -/

private lemma norm_neg_logDeriv_riemannZeta_two_le_twenty (t : ℝ) :
    ‖-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)‖ ≤ 20 := by
  set s : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hs_re : s.re = 2 := by simp [s]
  rw [norm_neg, logDeriv_apply]
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
    (by linarith : 1 < s.re)
  have hnegL : deriv riemannZeta s / riemannZeta s =
      -LSeries (fun n ↦ (Λ n : ℂ)) s := by
    rw [hL]; ring
  rw [hnegL, norm_neg, LSeries]
  have hsumm_dom : Summable (fun n : ℕ ↦ 4 * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)).mul_left 4
  have hterm_le : ∀ n : ℕ,
      ‖LSeries.term (fun k ↦ (Λ k : ℂ)) s n‖ ≤ 4 * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.norm_term_eq]
      simp only [hn, ↓reduceIte, hs_re, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hΛ : Λ n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
      have hlog_le : Real.log n ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 (1 / 4 : ℝ))
        rw [Real.log_rpow hn0] at h1
        linarith
      have hpow_le : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      calc Λ n / (n : ℝ) ^ (2 : ℝ)
          ≤ Λ n / (n : ℝ) ^ (3 / 2 : ℝ) :=
            div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity) hpow_le
        _ ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) / (n : ℝ) ^ (3 / 2 : ℝ) :=
            div_le_div_of_nonneg_right (hΛ.trans hlog_le) (by positivity)
        _ = 4 * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
            rw [mul_div_assoc, ← Real.rpow_sub hn0,
              show (1 / 4 : ℝ) - 3 / 2 = -(5 / 4 : ℝ) by norm_num, Real.rpow_neg hn0.le]
  have hsumm_norm : Summable (fun n : ℕ ↦ ‖LSeries.term (fun k ↦ (Λ k : ℂ)) s n‖) :=
    hsumm_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  refine (norm_tsum_le_tsum_norm hsumm_norm).trans ?_
  refine (hsumm_norm.tsum_le_tsum hterm_le hsumm_dom).trans ?_
  rw [tsum_mul_left]
  have hz54 : ∑' n : ℕ, ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ ≤ 5 := by
    have hzeta := zeta_eq_tsum_one_div_nat_cpow (s := ((5 / 4 : ℝ) : ℂ)) (by norm_num)
    have heq_sum :
        (∑' n : ℕ, ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) = (riemannZeta (5 / 4 : ℝ)).re := by
      rw [hzeta]
      have hre : (∑' n : ℕ, 1 / (n : ℂ) ^ ((5 / 4 : ℝ) : ℂ)) =
          ((∑' n : ℕ, ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        congr 1 with n
        rw [one_div, Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg n),
          Complex.ofReal_natCast]
      rw [hre, Complex.ofReal_re]
    rw [heq_sum]
    refine (Complex.re_le_norm _).trans ?_
    have hne : ((5 / 4 : ℝ) : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    have hb := ExplicitPrimeAbundancy.norm_riemannZeta_le_of_re_pos (s := ((5 / 4 : ℝ) : ℂ))
      (by norm_num) hne
    have h1 : ‖((5 / 4 : ℝ) : ℂ) - 1‖ = 1 / 4 := by
      rw [show ((5 / 4 : ℝ) : ℂ) - 1 = ((1 / 4 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real]
      norm_num
    have h2 : ‖((5 / 4 : ℝ) : ℂ)‖ = 5 / 4 := by rw [Complex.norm_real]; norm_num
    rw [h1, h2] at hb
    norm_num at hb
    simpa using hb
  linarith

private lemma integrable_hannIntegrand_two {L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    Integrable (fun t : ℝ ↦ ExplicitPrimeAbundancy.hannIntegrand L x ((2 : ℂ) + (t : ℂ) * I)) := by
  have hvi := ExplicitPrimeAbundancy.verticalIntegrable_hannLaplace_div hL (by norm_num : (0 : ℝ) < 2)
  have hdom : Integrable (fun t : ℝ ↦
      (x ^ (2 : ℝ) * 20) *
        ‖ExplicitPrimeAbundancy.hannLaplace L ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I)‖) :=
    hvi.norm.const_mul (x ^ (2 : ℝ) * 20)
  have hcont : Continuous
      (fun t : ℝ ↦ ExplicitPrimeAbundancy.hannIntegrand L x ((2 : ℂ) + (t : ℂ) * I)) := by
    have hline : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have heq : (fun t : ℝ ↦ ExplicitPrimeAbundancy.hannIntegrand L x ((2 : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ ↦
          ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) * (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I))) *
            (ExplicitPrimeAbundancy.hannLaplace L ((2 : ℂ) + (t : ℂ) * I) /
              ((2 : ℂ) + (t : ℂ) * I)) := by
      ext t; exact ExplicitPrimeAbundancy.hannIntegrand_def L x _
    rw [heq]
    refine Continuous.mul ?_ ?_
    · refine Continuous.mul ?_ ?_
      · exact continuous_iff_continuousAt.mpr fun t ↦
          ContinuousAt.comp (g := fun z : ℂ ↦ (x : ℂ) ^ z)
            (f := fun y : ℝ ↦ (2 : ℂ) + (y : ℂ) * I)
            (ExplicitPrimeAbundancy.analyticAt_ofReal_cpow hx _).continuousAt hline.continuousAt
      · refine Continuous.neg (continuous_iff_continuousAt.mpr fun t ↦ ?_)
        have hs1 : ((2 : ℂ) + (t : ℂ) * I) ≠ 1 := fun h ↦ by
          have := congrArg Complex.re h; norm_num at this
        have hζne : riemannZeta ((2 : ℂ) + (t : ℂ) * I) ≠ 0 :=
          riemannZeta_ne_zero_of_one_le_re (by simp)
        exact ContinuousAt.comp (g := logDeriv riemannZeta)
          (f := fun y : ℝ ↦ (2 : ℂ) + (y : ℂ) * I)
          (AnalyticAt.logDeriv
            (analyticOn_riemannZeta _ hs1) hζne).continuousAt hline.continuousAt
    · refine Continuous.div
        ((ExplicitPrimeAbundancy.differentiable_hannLaplace hL).continuous.comp hline)
        hline fun t ↦ ?_
      intro h; have := congrArg Complex.re h; norm_num at this
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [ExplicitPrimeAbundancy.hannIntegrand_def, norm_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, show ((2 : ℂ) + (t : ℂ) * I).re = 2 by simp]
  have h1 := norm_neg_logDeriv_riemannZeta_two_le_twenty t
  have h2 : 0 ≤ ‖ExplicitPrimeAbundancy.hannLaplace L ((2 : ℂ) + (t : ℂ) * I) /
      ((2 : ℂ) + (t : ℂ) * I)‖ := norm_nonneg _
  have h3 : 0 ≤ x ^ (2 : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h3) h2

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma integrable_and_norm_left_vertical_integral_sharp {L x : ℝ}
    (hL : 0 < L) (hL1 : L ≤ 1) (hx : 0 < x) :
    Integrable (fun t : ℝ ↦
        ExplicitPrimeAbundancy.hannIntegrand L x (-(1 / 2 : ℂ) + (t : ℂ) * I)) ∧
      ‖(1 / (2 * (π : ℂ))) *
        ∫ t : ℝ, ExplicitPrimeAbundancy.hannIntegrand L x (-(1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
        hannLeftLineBoundSharp L x := by
  set f : ℝ → ℂ := fun t ↦
    ExplicitPrimeAbundancy.hannIntegrand L x (-(1 / 2 : ℂ) + (t : ℂ) * I)
  set A : ℝ := 4 * π / L
  have hA_gt12 : 12 < A := by
    have h1 : 12 < 4 * π := by linarith [Real.pi_gt_three]
    have h2 : 4 * π ≤ 4 * π / L := (le_div_iff₀ hL).mpr (by nlinarith [Real.pi_pos])
    linarith
  have hA_gt1 : 1 < A := by linarith
  have hA_pos : 0 < A := by linarith
  have hexpL : Real.exp (L / 2) ≤ 2 :=
    (Real.exp_le_exp.mpr (by linarith)).trans exp_half_le_two
  set M_A : ℝ := Real.log (A + 2) + 28
  have hM_A_ge1 : 1 ≤ M_A := by
    have : 0 ≤ Real.log (A + 2) := Real.log_nonneg (by linarith)
    dsimp only [M_A]; linarith
  set g : ℝ → ℝ := fun t ↦
    if |t| ≤ 1 then x ^ (-(1 / 2 : ℝ)) * 120
    else if |t| ≤ A then x ^ (-(1 / 2 : ℝ)) * (2 * M_A / |t|)
    else x ^ (-(1 / 2 : ℝ)) * (M_A / A * (16 * π ^ 2 / L ^ 3)) * |t| ^ (-(3 : ℝ))
  have hpt : ∀ t : ℝ, ‖f t‖ ≤ g t := by
    intro t
    set s : ℂ := -(1 / 2 : ℂ) + (t : ℂ) * I
    have hs_re : s.re = -(1 / 2 : ℝ) := by simp [s]
    have hs_im : s.im = t := by simp [s]
    have hx_pow : ‖(x : ℂ) ^ s‖ = x ^ (-(1 / 2 : ℝ)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, hs_re]
    have hld : ‖-logDeriv riemannZeta s‖ ≤ Real.log (|t| + 2) + 28 := by
      rw [norm_neg]; exact ExplicitPrimeAbundancy.norm_logDeriv_riemannZeta_neg_half t
    have hΦ_le2 : ‖ExplicitPrimeAbundancy.hannLaplace L s‖ ≤ 2 := by
      have h1 := ExplicitPrimeAbundancy.norm_hannLaplace_le_exp_of_re_ge
        (σ₀ := -(1 / 2 : ℝ)) hL (by rw [hs_re])
      have hmax : max (0 : ℝ) (-(-(1 / 2 : ℝ)) * L) = L / 2 := by
        rw [max_eq_right (by linarith)]; ring
      rw [hmax] at h1
      exact h1.trans hexpL
    have hf_eq :
        ‖f t‖ = x ^ (-(1 / 2 : ℝ)) * ‖-logDeriv riemannZeta s‖ *
          ‖ExplicitPrimeAbundancy.hannLaplace L s / s‖ := by
      simp only [f, ExplicitPrimeAbundancy.hannIntegrand_def, s, norm_mul, hx_pow]
    rw [hf_eq]
    have hx_nn : 0 ≤ x ^ (-(1 / 2 : ℝ)) := by positivity
    simp only [g]
    split_ifs with h1 h2
    · have hns : (1 / 2 : ℝ) ≤ ‖s‖ := by
        have := Complex.abs_re_le_norm s
        rw [hs_re] at this; norm_num at this; exact this
      have hdiv : ‖ExplicitPrimeAbundancy.hannLaplace L s / s‖ ≤ 4 := by
        rw [norm_div]
        calc ‖ExplicitPrimeAbundancy.hannLaplace L s‖ / ‖s‖ ≤ 2 / (1 / 2 : ℝ) :=
              div_le_div₀ (by norm_num) hΦ_le2 (by norm_num) hns
          _ = 4 := by norm_num
      have hlog3 : Real.log (|t| + 2) ≤ 2 := by
        have h3le : |t| + 2 ≤ Real.exp 2 := by
          have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          nlinarith
        exact (Real.log_le_iff_le_exp (by linarith [abs_nonneg t])).mpr h3le
      have hprod : ‖-logDeriv riemannZeta s‖ *
          ‖ExplicitPrimeAbundancy.hannLaplace L s / s‖ ≤ 120 := by
        have hld' : ‖-logDeriv riemannZeta s‖ ≤ 30 := by linarith
        nlinarith [norm_nonneg (-logDeriv riemannZeta s),
          norm_nonneg (ExplicitPrimeAbundancy.hannLaplace L s / s)]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod hx_nn
    · push Not at h1
      have hns : |t| ≤ ‖s‖ := by simpa [hs_im] using Complex.abs_im_le_norm s
      have hdiv : ‖ExplicitPrimeAbundancy.hannLaplace L s / s‖ ≤ 2 / |t| := by
        rw [norm_div]
        exact div_le_div₀ (by norm_num) hΦ_le2 (by linarith) hns
      have hlogA : Real.log (|t| + 2) ≤ Real.log (A + 2) :=
        Real.log_le_log (by linarith) (by linarith)
      have hprod : ‖-logDeriv riemannZeta s‖ *
          ‖ExplicitPrimeAbundancy.hannLaplace L s / s‖ ≤ 2 * M_A / |t| := by
        have hld' : ‖-logDeriv riemannZeta s‖ ≤ M_A := by dsimp only [M_A]; linarith
        calc ‖-logDeriv riemannZeta s‖ * ‖ExplicitPrimeAbundancy.hannLaplace L s / s‖
            ≤ M_A * (2 / |t|) :=
              mul_le_mul hld' hdiv (norm_nonneg _) (by linarith)
          _ = 2 * M_A / |t| := by ring
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod hx_nn
    · push Not at h1 h2
      have hω : 2 * π / L < |s.im| := by
        rw [hs_im]
        have : 0 < 2 * π / L := by positivity
        have : A = 2 * (2 * π / L) := by simp only [A]; ring
        linarith
      have hdec := ExplicitPrimeAbundancy.norm_hannLaplace_decay_of_re_ge
        (σ₀ := -(1 / 2 : ℝ)) hL (by rw [hs_re]) hω
      rw [hs_im] at hdec
      have hden_ge : (3 / 4 : ℝ) * |t| ^ 2 ≤ t ^ 2 - (2 * π / L) ^ 2 := by
        have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
        have h2' : 2 * (2 * π / L) < |t| := by
          have : A = 2 * (2 * π / L) := by simp only [A]; ring
          linarith
        nlinarith [show (0 : ℝ) < 2 * π / L by positivity]
      have hns : |t| ≤ ‖s‖ := by simpa [hs_im] using Complex.abs_im_le_norm s
      have hdiv : ‖ExplicitPrimeAbundancy.hannLaplace L s / s‖ ≤ (16 * π ^ 2 / L ^ 3) / |t| ^ 4 := by
        rw [norm_div]
        have hnum_le : (1 + Real.exp (-L * -(1 / 2 : ℝ))) * (4 * π ^ 2 / L ^ 3) ≤
            12 * π ^ 2 / L ^ 3 := by
          have hex : Real.exp (-L * -(1 / 2 : ℝ)) = Real.exp (L / 2) := by congr 1; ring
          rw [hex]
          have h1' : (1 + Real.exp (L / 2)) * (4 * π ^ 2 / L ^ 3) ≤ 3 * (4 * π ^ 2 / L ^ 3) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          exact h1'.trans_eq (by ring)
        have ht_pos : 0 < |t| := by linarith
        have hΦ_bd : ‖ExplicitPrimeAbundancy.hannLaplace L s‖ ≤ (16 * π ^ 2 / L ^ 3) / |t| ^ 3 := by
          calc ‖ExplicitPrimeAbundancy.hannLaplace L s‖
              ≤ (1 + Real.exp (-L * -(1 / 2 : ℝ))) * (4 * π ^ 2 / L ^ 3) /
                  (|t| * (t ^ 2 - (2 * π / L) ^ 2)) := hdec
            _ ≤ (12 * π ^ 2 / L ^ 3) / (|t| * ((3 / 4 : ℝ) * |t| ^ 2)) :=
                  div_le_div₀ (by positivity) hnum_le (by positivity)
                    (mul_le_mul_of_nonneg_left hden_ge ht_pos.le)
            _ = (16 * π ^ 2 / L ^ 3) / |t| ^ 3 := by field_simp [ht_pos.ne', hL.ne']; ring
        calc ‖ExplicitPrimeAbundancy.hannLaplace L s‖ / ‖s‖
            ≤ ((16 * π ^ 2 / L ^ 3) / |t| ^ 3) / |t| :=
              div_le_div₀ (by positivity) hΦ_bd ht_pos hns
          _ = (16 * π ^ 2 / L ^ 3) / |t| ^ 4 := by rw [div_div]; ring
      have hld_lin : ‖-logDeriv riemannZeta s‖ ≤ (M_A / A) * |t| := by
        have hlog_sub : Real.log (|t| + 2) - Real.log (A + 2) ≤ |t| / A - 1 := by
          have hA2_pos : 0 < A + 2 := by linarith
          have ht2_pos : 0 < |t| + 2 := by linarith
          rw [← Real.log_div ht2_pos.ne' hA2_pos.ne']
          have hlog_le := Real.log_le_sub_one_of_pos (div_pos ht2_pos hA2_pos)
          have hdiv_le : (|t| + 2) / (A + 2) - 1 ≤ |t| / A - 1 := by
            rw [div_sub_one hA2_pos.ne', div_sub_one hA_pos.ne']
            have : |t| + 2 - (A + 2) = |t| - A := by ring
            rw [this]
            exact div_le_div_of_nonneg_left (by linarith) hA_pos (by linarith)
          exact hlog_le.trans hdiv_le
        have hstep : Real.log (|t| + 2) + 28 ≤ M_A + (|t| / A - 1) := by
          dsimp only [M_A]; linarith
        have hmul_tail : |t| / A - 1 ≤ M_A * (|t| / A - 1) :=
          le_mul_of_one_le_left (by rw [sub_nonneg, one_le_div hA_pos]; exact h2.le) hM_A_ge1
        have heq : M_A + M_A * (|t| / A - 1) = (M_A / A) * |t| := by ring
        linarith
      have ht_pos : 0 < |t| := by linarith
      have hrpow : |t| ^ (-(3 : ℝ)) = 1 / |t| ^ 3 := by
        rw [Real.rpow_neg ht_pos.le, one_div]; norm_cast
      have hprod : ‖-logDeriv riemannZeta s‖ *
          ‖ExplicitPrimeAbundancy.hannLaplace L s / s‖ ≤
          (M_A / A * (16 * π ^ 2 / L ^ 3)) * |t| ^ (-(3 : ℝ)) := by
        calc ‖-logDeriv riemannZeta s‖ * ‖ExplicitPrimeAbundancy.hannLaplace L s / s‖
            ≤ ((M_A / A) * |t|) * ((16 * π ^ 2 / L ^ 3) / |t| ^ 4) :=
              mul_le_mul hld_lin hdiv (norm_nonneg _) (by positivity)
          _ = (M_A / A * (16 * π ^ 2 / L ^ 3)) * (1 / |t| ^ 3) := by
              field_simp [ht_pos.ne', hL.ne', hA_pos.ne']
          _ = (M_A / A * (16 * π ^ 2 / L ^ 3)) * |t| ^ (-(3 : ℝ)) := by rw [hrpow]
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod hx_nn
  have hcont_f : Continuous f := by
    have hline : Continuous (fun t : ℝ ↦ -(1 / 2 : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have heq : f = fun t : ℝ ↦
        ((x : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * I) *
          (-logDeriv riemannZeta (-(1 / 2 : ℂ) + (t : ℂ) * I))) *
          (ExplicitPrimeAbundancy.hannLaplace L (-(1 / 2 : ℂ) + (t : ℂ) * I) /
            (-(1 / 2 : ℂ) + (t : ℂ) * I)) := by
      ext t; exact ExplicitPrimeAbundancy.hannIntegrand_def L x _
    rw [heq]
    refine Continuous.mul ?_ ?_
    · refine Continuous.mul ?_ ?_
      · exact continuous_iff_continuousAt.mpr fun t ↦
          ContinuousAt.comp (g := fun z : ℂ ↦ (x : ℂ) ^ z)
            (f := fun y : ℝ ↦ -(1 / 2 : ℂ) + (y : ℂ) * I)
            (ExplicitPrimeAbundancy.analyticAt_ofReal_cpow hx _).continuousAt hline.continuousAt
      · refine Continuous.neg (continuous_iff_continuousAt.mpr fun t ↦ ?_)
        have hs1 : -(1 / 2 : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
          have := congrArg Complex.re h; norm_num at this
        have hζne : riemannZeta (-(1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0 :=
          ExplicitPrimeAbundancy.riemannZeta_ne_zero_of_neg_three_quarters_le_re_of_le_zero
            (by simp; norm_num) (by simp)
        exact ContinuousAt.comp (g := logDeriv riemannZeta)
          (f := fun y : ℝ ↦ -(1 / 2 : ℂ) + (y : ℂ) * I)
          (AnalyticAt.logDeriv
            (analyticOn_riemannZeta _ hs1) hζne).continuousAt hline.continuousAt
    · refine Continuous.div
        ((ExplicitPrimeAbundancy.differentiable_hannLaplace hL).continuous.comp hline)
        hline fun t ↦ ?_
      intro h; have := congrArg Complex.re h; norm_num at this
  have hg_even : ∀ t : ℝ, g (-t) = g t := fun t ↦ by simp [g]
  have hcongr1 : EqOn g (fun _ : ℝ ↦ x ^ (-(1 / 2 : ℝ)) * 120) (Ioc 0 1) := by
    intro t ht; simp [g, abs_of_pos ht.1, ht.2]
  have hcongr2 : EqOn g (fun t : ℝ ↦ x ^ (-(1 / 2 : ℝ)) * (2 * M_A / t)) (Ioc 1 A) := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    simp [g, abs_of_pos ht_pos, not_le.mpr ht.1, ht.2]
  have hcongr3 : EqOn g
      (fun t : ℝ ↦ x ^ (-(1 / 2 : ℝ)) * (M_A / A * (16 * π ^ 2 / L ^ 3)) * t ^ (-(3 : ℝ)))
      (Ioi A) := by
    intro t ht
    have hgtA : A < t := mem_Ioi.mp ht
    have ht_pos : 0 < t := hA_pos.trans hgtA
    have hgt1 : ¬(t ≤ 1) := by linarith
    simp [g, abs_of_pos ht_pos, hgt1, not_le.mpr hgtA]
  have hg1 : IntegrableOn g (Ioc 0 1) volume :=
    (integrableOn_const (by simp : volume (Ioc (0 : ℝ) 1) ≠ ⊤)).congr_fun hcongr1.symm
      measurableSet_Ioc
  have hg2 : IntegrableOn g (Ioc 1 A) volume := by
    have hcont : ContinuousOn (fun t : ℝ ↦ x ^ (-(1 / 2 : ℝ)) * (2 * M_A / t)) (Icc 1 A) :=
      continuousOn_const.mul (continuousOn_const.div continuousOn_id fun t ht ↦ by linarith [ht.1])
    exact (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun hcongr2.symm
      measurableSet_Ioc
  have hg3 : IntegrableOn g (Ioi A) volume := by
    have hbase : IntegrableOn
        (fun t : ℝ ↦ (x ^ (-(1 / 2 : ℝ)) * (M_A / A * (16 * π ^ 2 / L ^ 3))) * t ^ (-(3 : ℝ)))
        (Ioi A) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) < -1) hA_pos).const_mul _
    exact hbase.congr_fun hcongr3.symm measurableSet_Ioi
  have hg_Ioi : IntegrableOn g (Ioi 0) volume := by
    have hun1 : Ioc (0 : ℝ) 1 ∪ Ioc 1 A = Ioc 0 A := Ioc_union_Ioc_eq_Ioc (by norm_num) hA_gt1.le
    have hun2 : Ioc (0 : ℝ) A ∪ Ioi A = Ioi 0 := Ioc_union_Ioi_eq_Ioi hA_pos.le
    rw [← hun2, ← hun1]
    exact (hg1.union hg2).union hg3
  have hg_Iic : IntegrableOn g (Iic 0) volume := by
    have hIio : IntegrableOn g (Iio 0) volume := by
      have hcomp := hg_Ioi.comp_neg
      simpa only [neg_Ioi, neg_zero, hg_even] using hcomp
    exact hIio.congr_set_ae Iio_ae_eq_Iic.symm
  have hg_int : Integrable g := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hg_Iic.union hg_Ioi
  have hf_int : Integrable f :=
    hg_int.mono' hcont_f.aestronglyMeasurable (Filter.Eventually.of_forall hpt)
  refine ⟨hf_int, ?_⟩
  have hint_g_Ioi : ∫ t in Ioi (0 : ℝ), g t =
      x ^ (-(1 / 2 : ℝ)) * (120 + 2 * M_A * Real.log A + M_A / (8 * π)) := by
    have hun1 : Ioc (0 : ℝ) 1 ∪ Ioc 1 A = Ioc 0 A := Ioc_union_Ioc_eq_Ioc (by norm_num) hA_gt1.le
    have hun2 : Ioc (0 : ℝ) A ∪ Ioi A = Ioi 0 := Ioc_union_Ioi_eq_Ioi hA_pos.le
    have hdisj1 : Disjoint (Ioc (0 : ℝ) 1) (Ioc 1 A) :=
      Set.disjoint_left.mpr fun t h1 h2 ↦ by linarith [h1.2, h2.1]
    have hdisj2 : Disjoint (Ioc (0 : ℝ) A) (Ioi A) :=
      Set.disjoint_left.mpr fun t h1 h2 ↦ by linarith [h1.2, mem_Ioi.mp h2]
    rw [← hun2, setIntegral_union hdisj2 measurableSet_Ioi (hun1 ▸ hg1.union hg2) hg3,
      ← hun1, setIntegral_union hdisj1 measurableSet_Ioc hg1 hg2]
    have hi1 : ∫ t in Ioc (0 : ℝ) 1, g t = x ^ (-(1 / 2 : ℝ)) * 120 := by
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr1]
      simp
    have hi2 : ∫ t in Ioc (1 : ℝ) A, g t = x ^ (-(1 / 2 : ℝ)) * (2 * M_A * Real.log A) := by
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr2,
        ← intervalIntegral.integral_of_le hA_gt1.le]
      have hrew : (fun t : ℝ ↦ x ^ (-(1 / 2 : ℝ)) * (2 * M_A / t)) =
          fun t : ℝ ↦ (x ^ (-(1 / 2 : ℝ)) * (2 * M_A)) * t⁻¹ := by
        ext t; ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one hA_pos, div_one]
      ring
    have hi3 : ∫ t in Ioi A, g t = x ^ (-(1 / 2 : ℝ)) * (M_A / (8 * π)) := by
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr3, integral_const_mul,
        integral_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) < -1) hA_pos]
      have hr : -A ^ (-(3 : ℝ) + 1) / (-(3 : ℝ) + 1) = 1 / (2 * A ^ 2) := by
        rw [show -(3 : ℝ) + 1 = -(2 : ℝ) by norm_num, Real.rpow_neg hA_pos.le, Real.rpow_two]
        field_simp [hA_pos.ne']
      rw [hr, mul_assoc]
      congr 1
      simp only [A]
      field_simp [Real.pi_pos.ne', hL.ne']
      ring
    rw [hi1, hi2, hi3]; ring
  have hint_g : ∫ t : ℝ, g t = 2 * ∫ t in Ioi (0 : ℝ), g t := by
    have hneg := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := g)
    simp only [neg_zero, hg_even] at hneg
    rw [← intervalIntegral.integral_Iic_add_Ioi hg_Iic hg_Ioi, hneg]
    ring
  have hnorm_le : ‖(1 / (2 * (π : ℂ))) * ∫ t : ℝ, f t‖ ≤ (1 / π) * ∫ t in Ioi (0 : ℝ), g t := by
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have h1 : ‖∫ t : ℝ, f t‖ ≤ ∫ t : ℝ, g t :=
      (norm_integral_le_integral_norm f).trans (integral_mono hf_int.norm hg_int hpt)
    rw [hint_g] at h1
    calc 1 / (2 * π) * ‖∫ t : ℝ, f t‖ ≤ 1 / (2 * π) * (2 * ∫ t in Ioi (0 : ℝ), g t) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / π) * ∫ t in Ioi (0 : ℝ), g t := by field_simp [Real.pi_pos.ne']
  refine hnorm_le.trans ?_
  rw [hint_g_Ioi]
  unfold hannLeftLineBoundSharp
  have hx_nn : 0 ≤ x ^ (-(1 / 2 : ℝ)) := by positivity
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have h1 : 120 / π ≤ 40 := by rw [div_le_iff₀ Real.pi_pos]; linarith
  have h2 : 2 / π ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith
  have h3 : 1 / (8 * π ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg hA_gt1.le
  have hM_A_nn : 0 ≤ M_A := by linarith
  have hprod_le : (2 / π) * (M_A * Real.log A) ≤ M_A * Real.log A := by
    nlinarith [mul_nonneg hM_A_nn hlogA_nn]
  have htail_le : (1 / (8 * π ^ 2)) * M_A ≤ M_A :=
    mul_le_of_le_one_left hM_A_nn h3
  have hrew : (1 / π) * (x ^ (-(1 / 2 : ℝ)) * (120 + 2 * M_A * Real.log A + M_A / (8 * π))) =
      x ^ (-(1 / 2 : ℝ)) *
        (120 / π + (2 / π) * (M_A * Real.log A) + (1 / (8 * π ^ 2)) * M_A) := by
    ring
  rw [hrew]
  refine mul_le_mul_of_nonneg_left ?_ hx_nn
  change 120 / π + (2 / π) * (M_A * Real.log A) + (1 / (8 * π ^ 2)) * M_A ≤
    40 + M_A * (Real.log A + 1)
  linarith

/-! ### 3. Unconditional Hann Difference Explicit Formula -/

private lemma cpow_ofReal_conj {x : ℝ} (hx : 0 < x) (ρ : ℂ) :
    (x : ℂ) ^ conj ρ = conj ((x : ℂ) ^ ρ) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0, Complex.cpow_def_of_ne_zero hx0,
    ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hx.le, Complex.conj_ofReal]

/-- Conjugation symmetry bound for the finite-strip zero difference sum. -/
theorem norm_zero_diff_sum_le {L x₁ x₂ T : ℝ} (_hL : 0 < L) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    ‖∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip T).toFinset,
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
          (((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) *
            (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ))‖ ≤
      2 * zetaZeroDiffSum L x₁ x₂ T := by
  classical
  set ξ := TauCeti.LFunctions.zetaEntireCompletion
  have hfinT := ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip T
  set Z : Finset ℂ := hfinT.toFinset
  set Zpos : Finset ℂ := Z.filter (fun ρ ↦ 0 < ρ.im)
  set Zneg : Finset ℂ := Z.filter (fun ρ ↦ ρ.im < 0)
  have hterm_norm : ∀ ρ : ℂ,
      ‖(analyticOrderNatAt ξ ρ : ℂ) *
          (((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ))‖ =
        (analyticOrderNatAt ξ ρ : ℝ) * ‖((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) / ρ‖ *
          ‖ExplicitPrimeAbundancy.hannLaplace L ρ‖ := by
    intro ρ
    rw [show ((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ) =
        (((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) / ρ) * ExplicitPrimeAbundancy.hannLaplace L ρ by ring]
    rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
  have hsplit : Z = Zpos ∪ Zneg := by
    ext ρ
    simp only [Zpos, Zneg, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hρ
      have hξ0 : ξ ρ = 0 := (hfinT.mem_toFinset.mp hρ).1
      have hne : ρ.im ≠ 0 :=
        fun h ↦ ExplicitPrimeAbundancy.zetaEntireCompletion_ne_zero_of_im_eq_zero_aux h hξ0
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨hρ, h⟩
      · exact Or.inl ⟨hρ, h⟩
    · rintro (⟨hρ, _⟩ | ⟨hρ, _⟩) <;> exact hρ
  have hdisj : Disjoint Zpos Zneg :=
    Finset.disjoint_left.mpr fun ρ h1 h2 ↦ by
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hconj_sum :
      ∑ ρ ∈ Zneg, (analyticOrderNatAt ξ ρ : ℝ) *
          ‖((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) / ρ‖ * ‖ExplicitPrimeAbundancy.hannLaplace L ρ‖ =
        ∑ ρ ∈ Zpos, (analyticOrderNatAt ξ ρ : ℝ) *
          ‖((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) / ρ‖ * ‖ExplicitPrimeAbundancy.hannLaplace L ρ‖ := by
    refine Finset.sum_bij (fun ρ _ ↦ conj ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      obtain ⟨hρZ, _⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hξ0, hρT⟩ := hfinT.mem_toFinset.mp hρZ
      refine Finset.mem_filter.mpr ⟨hfinT.mem_toFinset.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [ExplicitPrimeAbundancy.zetaEntireCompletion_conj, hξ0, map_zero]
      · simpa using hρT
      · simp; linarith [(Finset.mem_filter.mp hρ).2]
    · intro a _ b _ hab
      simpa using congrArg conj hab
    · intro ρ hρ
      obtain ⟨hρZ, _⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hξ0, hρT⟩ := hfinT.mem_toFinset.mp hρZ
      refine ⟨conj ρ, Finset.mem_filter.mpr ⟨hfinT.mem_toFinset.mpr ⟨?_, ?_⟩, ?_⟩,
        Complex.conj_conj ρ⟩
      · rw [ExplicitPrimeAbundancy.zetaEntireCompletion_conj, hξ0, map_zero]
      · simpa using hρT
      · simp; linarith [(Finset.mem_filter.mp hρ).2]
    · intro ρ _
      rw [ExplicitPrimeAbundancy.analyticOrderNatAt_zetaEntireCompletion_conj_aux ρ]
      have hdiff_conj :
          ((x₂ : ℂ) ^ conj ρ - (x₁ : ℂ) ^ conj ρ) / conj ρ =
            conj (((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) / ρ) := by
        rw [cpow_ofReal_conj hx₂, cpow_ofReal_conj hx₁, ← map_sub, ← map_div₀]
      rw [hdiff_conj, Complex.norm_conj, ExplicitPrimeAbundancy.hannLaplace_conj, Complex.norm_conj]
  have hZpos_eq :
      ∑ ρ ∈ Zpos, (analyticOrderNatAt ξ ρ : ℝ) *
          ‖((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) / ρ‖ * ‖ExplicitPrimeAbundancy.hannLaplace L ρ‖ =
        zetaZeroDiffSum L x₁ x₂ T := by
    unfold zetaZeroDiffSum
    rw [finsum_eq_sum_of_support_subset _ (s := Zpos)]
    · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      obtain ⟨hρZ, hρim⟩ := Finset.mem_filter.mp hρ
      obtain ⟨_, hρT⟩ := hfinT.mem_toFinset.mp hρZ
      rw [abs_of_pos hρim] at hρT
      simp [ξ, hρim, hρT]
    · intro ρ hρ
      rw [Function.mem_support] at hρ
      have hcond : 0 < ρ.im ∧ ρ.im ≤ T := by
        by_contra h
        exact hρ (by simp [h])
      have hord_ne : analyticOrderNatAt ξ ρ ≠ 0 := by
        intro h0; apply hρ; simp [ξ, hcond, h0]
      have hξ0 : ξ ρ = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hord_ne
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨hfinT.mem_toFinset.mpr ⟨hξ0, by rw [abs_of_pos hcond.1]; exact hcond.2⟩, hcond.1⟩)
  calc ‖∑ ρ ∈ Z, (analyticOrderNatAt ξ ρ : ℂ) *
          (((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ))‖
      ≤ ∑ ρ ∈ Z, ‖(analyticOrderNatAt ξ ρ : ℂ) *
          (((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ))‖ :=
        norm_sum_le _ _
    _ = ∑ ρ ∈ Z, (analyticOrderNatAt ξ ρ : ℝ) *
          ‖((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) / ρ‖ * ‖ExplicitPrimeAbundancy.hannLaplace L ρ‖ :=
        Finset.sum_congr rfl fun ρ _ ↦ hterm_norm ρ
    _ = (∑ ρ ∈ Zpos, (analyticOrderNatAt ξ ρ : ℝ) *
            ‖((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) / ρ‖ * ‖ExplicitPrimeAbundancy.hannLaplace L ρ‖) +
          (∑ ρ ∈ Zneg, (analyticOrderNatAt ξ ρ : ℝ) *
            ‖((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) / ρ‖ * ‖ExplicitPrimeAbundancy.hannLaplace L ρ‖) := by
        rw [hsplit, Finset.sum_union hdisj]
    _ = 2 * zetaZeroDiffSum L x₁ x₂ T := by rw [hconj_sum, hZpos_eq]; ring

private lemma hann_single_point_limit_seq {L x C : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) (hx : 1 ≤ x)
    (hC_pos : 0 < C) {Tseq : ℕ → ℝ}
    (hT_gt : ∀ k : ℕ, (k : ℝ) + 4 < Tseq k)
    (hT_no : ∀ k : ℕ, ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 → |ρ.im| ≠ Tseq k)
    (hT_ld : ∀ k : ℕ, ∀ σ : ℝ, -(1 / 2 : ℝ) ≤ σ → σ ≤ 2 →
      ‖logDeriv riemannZeta ((σ : ℂ) + (Tseq k : ℂ) * I)‖ ≤ C * ((k : ℝ) + 4) ^ 3 ∧
      ‖logDeriv riemannZeta ((σ : ℂ) + ((-Tseq k : ℝ) : ℂ) * I)‖ ≤ C * ((k : ℝ) + 4) ^ 3) :
    let Llim : ℂ := (1 / (2 * (π : ℂ))) *
      ∫ t : ℝ, ExplicitPrimeAbundancy.hannIntegrand L x (-(1 / 2 : ℂ) + (t : ℂ) * I)
    let Zseq : ℕ → ℂ := fun k ↦
      ∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip (Tseq k)).toFinset,
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
          ((x : ℂ) ^ ρ * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ))
    ‖Llim‖ ≤ hannLeftLineBoundSharp L x ∧
      Tendsto Zseq atTop
        (𝓝 ((x : ℂ) * ExplicitPrimeAbundancy.hannLaplace L 1 - logDeriv riemannZeta 0 -
          ((hannPsi L x : ℝ) : ℂ) + Llim)) := by
  have hx_pos : 0 < x := by linarith
  have hint_two := integrable_hannIntegrand_two hL hx_pos
  obtain ⟨hint_neg, hleft_bd⟩ := integrable_and_norm_left_vertical_integral_sharp hL hL1 hx_pos
  have hT_top : Tendsto Tseq atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (hT_gt k).le)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hT_bot : Tendsto (fun k ↦ -Tseq k) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hT_top
  set Rseq : ℕ → ℂ := fun k ↦
    (1 / (2 * (π : ℂ))) *
      (∫ y in (-Tseq k)..(Tseq k),
        ExplicitPrimeAbundancy.hannIntegrand L x ((2 : ℂ) + (y : ℂ) * I))
  set Lseq : ℕ → ℂ := fun k ↦
    (1 / (2 * (π : ℂ))) *
      (∫ y in (-Tseq k)..(Tseq k),
        ExplicitPrimeAbundancy.hannIntegrand L x (-(1 / 2 : ℂ) + (y : ℂ) * I))
  set Hseq : ℕ → ℂ := fun k ↦
    (1 / (2 * (π : ℂ) * I)) *
      (∫ σ in (-(1 / 2 : ℝ))..2,
        ExplicitPrimeAbundancy.hannIntegrand L x ((σ : ℂ) + ((-Tseq k : ℝ) : ℂ) * I)) -
    (1 / (2 * (π : ℂ) * I)) *
      (∫ σ in (-(1 / 2 : ℝ))..2,
        ExplicitPrimeAbundancy.hannIntegrand L x ((σ : ℂ) + (Tseq k : ℂ) * I))
  set Rlim : ℂ :=
    (1 / (2 * (π : ℂ))) *
      ∫ y : ℝ, ExplicitPrimeAbundancy.hannIntegrand L x ((2 : ℂ) + (y : ℂ) * I)
  set Llim : ℂ :=
    (1 / (2 * (π : ℂ))) *
      ∫ y : ℝ, ExplicitPrimeAbundancy.hannIntegrand L x (-(1 / 2 : ℂ) + (y : ℂ) * I)
  set Zseq : ℕ → ℂ := fun k ↦
    ∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip (Tseq k)).toFinset,
      (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
        ((x : ℂ) ^ ρ * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ))
  have hR_tend : Tendsto Rseq atTop (𝓝 Rlim) :=
    (intervalIntegral_tendsto_integral hint_two hT_bot hT_top).const_mul _
  have hL_tend : Tendsto Lseq atTop (𝓝 Llim) :=
    (intervalIntegral_tendsto_integral hint_neg hT_bot hT_top).const_mul _
  have hH_tend : Tendsto (fun k ↦ ‖Hseq k‖) atTop (𝓝 0) := by
    set C_H : ℝ := 5 / (2 * π) * x ^ (2 : ℝ) * C * (16 * π ^ 2 / L ^ 3)
    have hK_tend : Tendsto (fun k : ℕ ↦ C_H / ((k : ℝ) + 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero_norm' ?_ hK_tend
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (4 * π / L)
    filter_upwards [Filter.eventually_ge_atTop k₀] with k hk
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hK_ge : 4 * π / L < (k : ℝ) + 4 := by
      have : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hT_ge : 4 * π / L < Tseq k := hK_ge.trans (hT_gt k)
    have hT_pos : 0 < Tseq k := lt_trans (by positivity) hT_ge
    have hK_pos : 0 < (k : ℝ) + 4 := by positivity
    have hedge : ∀ (t : ℝ), |t| = Tseq k →
        (∀ σ : ℝ, -(1 / 2 : ℝ) ≤ σ → σ ≤ 2 →
          ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * ((k : ℝ) + 4) ^ 3) →
        ‖(1 / (2 * (π : ℂ) * I)) *
          ∫ σ in (-(1 / 2 : ℝ))..2,
            ExplicitPrimeAbundancy.hannIntegrand L x ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          (1 / 2) * (C_H / ((k : ℝ) + 4)) := by
      intro t ht_abs hld_bd
      have hpt_bd : ∀ σ ∈ uIoc (-(1 / 2 : ℝ)) 2,
          ‖ExplicitPrimeAbundancy.hannIntegrand L x ((σ : ℂ) + (t : ℂ) * I)‖ ≤
            x ^ (2 : ℝ) * (C * ((k : ℝ) + 4) ^ 3) * ((16 * π ^ 2 / L ^ 3) / (Tseq k) ^ 4) := by
        intro σ hσ
        rw [uIoc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 2)] at hσ
        set s : ℂ := (σ : ℂ) + (t : ℂ) * I
        have hs_re : s.re = σ := by simp [s]
        have hs_im : s.im = t := by simp [s]
        have hx_le : ‖(x : ℂ) ^ s‖ ≤ x ^ (2 : ℝ) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hs_re]
          exact Real.rpow_le_rpow_of_exponent_le hx hσ.2
        have hld' : ‖-logDeriv riemannZeta s‖ ≤ C * ((k : ℝ) + 4) ^ 3 := by
          rw [norm_neg]; exact hld_bd σ hσ.1.le hσ.2
        have hω : 2 * π / L < |s.im| := by
          rw [hs_im, ht_abs]
          have : 0 < 2 * π / L := by positivity
          have : 4 * π / L = 2 * (2 * π / L) := by ring
          linarith
        have hdec := ExplicitPrimeAbundancy.norm_hannLaplace_decay_of_re_ge
          (σ₀ := -(1 / 2 : ℝ)) hL (by rw [hs_re]; exact hσ.1.le) hω
        rw [hs_im, ht_abs] at hdec
        have hsq : t ^ 2 = (Tseq k) ^ 2 := by rw [← sq_abs t, ht_abs]
        rw [hsq] at hdec
        have hden_ge : (3 / 4 : ℝ) * (Tseq k) ^ 2 ≤ (Tseq k) ^ 2 - (2 * π / L) ^ 2 := by
          have h2' : 2 * (2 * π / L) < Tseq k := by
            have : 4 * π / L = 2 * (2 * π / L) := by ring
            linarith
          nlinarith [show (0 : ℝ) < 2 * π / L by positivity]
        have hexp_le : 1 + Real.exp (-L * -(1 / 2 : ℝ)) ≤ 3 := by
          have : Real.exp (-L * -(1 / 2 : ℝ)) = Real.exp (L / 2) := by congr 1; ring
          rw [this]
          linarith [(Real.exp_le_exp.mpr (by linarith : L / 2 ≤ 1 / 2)).trans exp_half_le_two]
        have hΦ_div : ‖ExplicitPrimeAbundancy.hannLaplace L s / s‖ ≤
            (16 * π ^ 2 / L ^ 3) / (Tseq k) ^ 4 := by
          rw [norm_div]
          have hns : Tseq k ≤ ‖s‖ := by
            rw [← ht_abs, ← hs_im]; exact Complex.abs_im_le_norm s
          have hΦ_le : ‖ExplicitPrimeAbundancy.hannLaplace L s‖ ≤
              (16 * π ^ 2 / L ^ 3) / (Tseq k) ^ 3 := by
            calc ‖ExplicitPrimeAbundancy.hannLaplace L s‖
                ≤ (1 + Real.exp (-L * -(1 / 2 : ℝ))) * (4 * π ^ 2 / L ^ 3) /
                    (Tseq k * ((Tseq k) ^ 2 - (2 * π / L) ^ 2)) := hdec
              _ ≤ (3 * (4 * π ^ 2 / L ^ 3)) / (Tseq k * ((3 / 4 : ℝ) * (Tseq k) ^ 2)) :=
                  div_le_div₀ (by positivity)
                    (mul_le_mul_of_nonneg_right hexp_le (by positivity))
                    (by positivity)
                    (mul_le_mul_of_nonneg_left hden_ge hT_pos.le)
              _ = (16 * π ^ 2 / L ^ 3) / (Tseq k) ^ 3 := by
                  field_simp [hT_pos.ne', hL.ne']; ring
          calc ‖ExplicitPrimeAbundancy.hannLaplace L s‖ / ‖s‖
              ≤ ((16 * π ^ 2 / L ^ 3) / (Tseq k) ^ 3) / Tseq k :=
                div_le_div₀ (by positivity) hΦ_le hT_pos hns
            _ = (16 * π ^ 2 / L ^ 3) / (Tseq k) ^ 4 := by rw [div_div]; ring
        rw [ExplicitPrimeAbundancy.hannIntegrand_def, norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul hx_le hld' (norm_nonneg _) (by positivity))
          hΦ_div (norm_nonneg _) (by positivity)
      have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpt_bd
      rw [show |(2 : ℝ) - -(1 / 2 : ℝ)| = 5 / 2 by norm_num] at hint_bd
      rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hK3T4 : ((k : ℝ) + 4) ^ 3 / (Tseq k) ^ 4 ≤ 1 / ((k : ℝ) + 4) := by
        have hT4 : ((k : ℝ) + 4) ^ 4 ≤ (Tseq k) ^ 4 :=
          pow_le_pow_left₀ hK_pos.le (hT_gt k).le 4
        rw [div_le_div_iff₀ (pow_pos hT_pos 4) hK_pos]
        nlinarith
      calc 1 / (2 * π) *
            ‖∫ σ in (-(1 / 2 : ℝ))..2,
              ExplicitPrimeAbundancy.hannIntegrand L x ((σ : ℂ) + (t : ℂ) * I)‖
          ≤ 1 / (2 * π) *
              (x ^ (2 : ℝ) * (C * ((k : ℝ) + 4) ^ 3) * ((16 * π ^ 2 / L ^ 3) / (Tseq k) ^ 4) *
                (5 / 2)) :=
            mul_le_mul_of_nonneg_left hint_bd (by positivity)
        _ = (1 / 2) * C_H * (((k : ℝ) + 4) ^ 3 / (Tseq k) ^ 4) := by
            simp only [C_H]; field_simp [Real.pi_pos.ne', hL.ne', hT_pos.ne']
        _ ≤ (1 / 2) * C_H * (1 / ((k : ℝ) + 4)) := by
            refine mul_le_mul_of_nonneg_left hK3T4 (by positivity)
        _ = (1 / 2) * (C_H / ((k : ℝ) + 4)) := by ring
    have hbot := hedge (-Tseq k) (by rw [abs_neg, abs_of_pos hT_pos])
      (fun σ h1 h2 ↦ (hT_ld k σ h1 h2).2)
    have htop := hedge (Tseq k) (abs_of_pos hT_pos)
      (fun σ h1 h2 ↦ (hT_ld k σ h1 h2).1)
    calc ‖Hseq k‖
        ≤ ‖(1 / (2 * (π : ℂ) * I)) *
            ∫ σ in (-(1 / 2 : ℝ))..2,
              ExplicitPrimeAbundancy.hannIntegrand L x ((σ : ℂ) + ((-Tseq k : ℝ) : ℂ) * I)‖ +
          ‖(1 / (2 * (π : ℂ) * I)) *
            ∫ σ in (-(1 / 2 : ℝ))..2,
              ExplicitPrimeAbundancy.hannIntegrand L x ((σ : ℂ) + (Tseq k : ℂ) * I)‖ :=
          norm_sub_le _ _
      _ ≤ (1 / 2) * (C_H / ((k : ℝ) + 4)) + (1 / 2) * (C_H / ((k : ℝ) + 4)) :=
          add_le_add hbot htop
      _ = C_H / ((k : ℝ) + 4) := by ring
  have hH_zero : Tendsto Hseq atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hH_tend
  have hperron := ExplicitPrimeAbundancy.hann_perron_formula hL hx
  have hRlim_eq : Rlim = ((hannPsi L x : ℝ) : ℂ) := by
    simpa [Rlim, hannPsi_def, ExplicitPrimeAbundancy.hannIntegrand_def] using hperron.symm
  have hZ_eq : ∀ k : ℕ,
      Zseq k = (x : ℂ) * ExplicitPrimeAbundancy.hannLaplace L 1 - logDeriv riemannZeta 0 -
        Rseq k + Lseq k - Hseq k := by
    intro k
    have hTk1 : 1 ≤ Tseq k := by linarith [hT_gt k]
    have hrect := ExplicitPrimeAbundancy.finite_rect_explicit_formula
      (L := L) (x := x) (T := Tseq k) hL hx_pos hTk1 (hT_no k)
    dsimp only [Zseq, Rseq, Lseq, Hseq] at hrect ⊢
    linear_combination hrect
  refine ⟨hleft_bd, ?_⟩
  change Tendsto (fun k ↦ Zseq k) atTop
    (𝓝 ((x : ℂ) * ExplicitPrimeAbundancy.hannLaplace L 1 - logDeriv riemannZeta 0 -
      ((hannPsi L x : ℝ) : ℂ) + Llim))
  rw [show (fun k ↦ Zseq k) = fun k ↦
      (x : ℂ) * ExplicitPrimeAbundancy.hannLaplace L 1 - logDeriv riemannZeta 0 -
        Rseq k + Lseq k - Hseq k from funext hZ_eq]
  rw [← hRlim_eq]
  simpa only [sub_zero] using (((tendsto_const_nhds
    (x := (x : ℂ) * ExplicitPrimeAbundancy.hannLaplace L 1 - logDeriv riemannZeta 0)).sub
      hR_tend).add hL_tend).sub hH_zero

/-- **Unconditional complex limit identity for the Hann-smoothed difference explicit formula**:
for any `0 < L ≤ 1`, `1 ≤ x₁`, `1 ≤ x₂`, and any pigeonhole sequence `Tseq` from
`ExplicitPrimeAbundancy.exists_good_height_and_logDeriv_bound`, the finite-strip difference zero
sum converges to `(x₂ - x₁) * Φ_L(1) + Ldiff - (hannPsi L x₂ - hannPsi L x₁)`, with the
`ζ'/ζ(0)` pole contribution canceling identically. -/
theorem hann_diff_explicit_formula_tendsto {L x₁ x₂ C : ℝ} (hL : 0 < L) (hL1 : L ≤ 1)
    (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂) (hC_pos : 0 < C) {Tseq : ℕ → ℝ}
    (hT_gt : ∀ k : ℕ, (k : ℝ) + 4 < Tseq k)
    (hT_no : ∀ k : ℕ, ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 → |ρ.im| ≠ Tseq k)
    (hT_ld : ∀ k : ℕ, ∀ σ : ℝ, -(1 / 2 : ℝ) ≤ σ → σ ≤ 2 →
      ‖logDeriv riemannZeta ((σ : ℂ) + (Tseq k : ℂ) * I)‖ ≤ C * ((k : ℝ) + 4) ^ 3 ∧
      ‖logDeriv riemannZeta ((σ : ℂ) + ((-Tseq k : ℝ) : ℂ) * I)‖ ≤ C * ((k : ℝ) + 4) ^ 3) :
    let Ldiff : ℂ := (1 / (2 * (π : ℂ))) *
      ∫ t : ℝ,
        (ExplicitPrimeAbundancy.hannIntegrand L x₂ (-(1 / 2 : ℂ) + (t : ℂ) * I) -
         ExplicitPrimeAbundancy.hannIntegrand L x₁ (-(1 / 2 : ℂ) + (t : ℂ) * I))
    let Zdiff : ℕ → ℂ := fun k ↦
      ∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip (Tseq k)).toFinset,
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
          (((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ))
    ‖Ldiff‖ ≤ hannLeftLineBoundSharp L x₁ + hannLeftLineBoundSharp L x₂ ∧
      Tendsto Zdiff atTop
        (𝓝 (((x₂ - x₁ : ℝ) : ℂ) * ExplicitPrimeAbundancy.hannLaplace L 1 + Ldiff -
          ((hannPsi L x₂ - hannPsi L x₁ : ℝ) : ℂ))) := by
  have hx₁_pos : 0 < x₁ := by linarith
  have hx₂_pos : 0 < x₂ := by linarith
  obtain ⟨hint₁, _⟩ := integrable_and_norm_left_vertical_integral_sharp hL hL1 hx₁_pos
  obtain ⟨hint₂, _⟩ := integrable_and_norm_left_vertical_integral_sharp hL hL1 hx₂_pos
  obtain ⟨hL₁_bd, hlim₁⟩ :=
    hann_single_point_limit_seq hL hL1 hx₁ hC_pos hT_gt hT_no hT_ld
  obtain ⟨hL₂_bd, hlim₂⟩ :=
    hann_single_point_limit_seq hL hL1 hx₂ hC_pos hT_gt hT_no hT_ld
  set Llim₁ : ℂ := (1 / (2 * (π : ℂ))) *
    ∫ t : ℝ, ExplicitPrimeAbundancy.hannIntegrand L x₁ (-(1 / 2 : ℂ) + (t : ℂ) * I)
  set Llim₂ : ℂ := (1 / (2 * (π : ℂ))) *
    ∫ t : ℝ, ExplicitPrimeAbundancy.hannIntegrand L x₂ (-(1 / 2 : ℂ) + (t : ℂ) * I)
  set Ldiff : ℂ := (1 / (2 * (π : ℂ))) *
    ∫ t : ℝ,
      (ExplicitPrimeAbundancy.hannIntegrand L x₂ (-(1 / 2 : ℂ) + (t : ℂ) * I) -
       ExplicitPrimeAbundancy.hannIntegrand L x₁ (-(1 / 2 : ℂ) + (t : ℂ) * I))
  have hLdiff_eq : Ldiff = Llim₂ - Llim₁ := by
    simp only [Ldiff, Llim₂, Llim₁]
    have hsub :
        (∫ t : ℝ,
            (ExplicitPrimeAbundancy.hannIntegrand L x₂ (-(1 / 2 : ℂ) + (t : ℂ) * I) -
             ExplicitPrimeAbundancy.hannIntegrand L x₁ (-(1 / 2 : ℂ) + (t : ℂ) * I))) =
          (∫ t : ℝ, ExplicitPrimeAbundancy.hannIntegrand L x₂ (-(1 / 2 : ℂ) + (t : ℂ) * I)) -
            (∫ t : ℝ, ExplicitPrimeAbundancy.hannIntegrand L x₁ (-(1 / 2 : ℂ) + (t : ℂ) * I)) :=
      MeasureTheory.integral_sub hint₂ hint₁
    rw [hsub, mul_sub]
  have hLdiff_bd : ‖Ldiff‖ ≤ hannLeftLineBoundSharp L x₁ + hannLeftLineBoundSharp L x₂ := by
    rw [hLdiff_eq]
    calc ‖Llim₂ - Llim₁‖ ≤ ‖Llim₂‖ + ‖Llim₁‖ := norm_sub_le _ _
      _ ≤ hannLeftLineBoundSharp L x₂ + hannLeftLineBoundSharp L x₁ := add_le_add hL₂_bd hL₁_bd
      _ = hannLeftLineBoundSharp L x₁ + hannLeftLineBoundSharp L x₂ := add_comm _ _
  have hZdiff_eq : ∀ k : ℕ,
      (∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip (Tseq k)).toFinset,
          (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
            (((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ))) =
        (∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip (Tseq k)).toFinset,
          (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
            ((x₂ : ℂ) ^ ρ * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ))) -
        (∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip (Tseq k)).toFinset,
          (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
            ((x₁ : ℂ) ^ ρ * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ))) := by
    intro k
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ _ ↦ by ring
  refine ⟨hLdiff_bd, ?_⟩
  simp_rw [hZdiff_eq]
  have hlim_sub := hlim₂.sub hlim₁
  have hlim_eq :
      ((x₂ : ℂ) * ExplicitPrimeAbundancy.hannLaplace L 1 - logDeriv riemannZeta 0 -
          ((hannPsi L x₂ : ℝ) : ℂ) + Llim₂) -
        ((x₁ : ℂ) * ExplicitPrimeAbundancy.hannLaplace L 1 - logDeriv riemannZeta 0 -
          ((hannPsi L x₁ : ℝ) : ℂ) + Llim₁) =
        ((x₂ - x₁ : ℝ) : ℂ) * ExplicitPrimeAbundancy.hannLaplace L 1 + Ldiff -
          ((hannPsi L x₂ - hannPsi L x₁ : ℝ) : ℂ) := by
    rw [hLdiff_eq]
    push_cast
    ring
  rwa [hlim_eq] at hlim_sub

/-- **Unconditional Hann-smoothed difference explicit formula**:
for `0 < L ≤ 1`, `1 ≤ x₁`, `1 ≤ x₂`, and any uniform bound `B` on `zetaZeroDiffSum L x₁ x₂ T`
(`1 ≤ T`),
`|(hannPsi L x₂ - hannPsi L x₁) - (x₂ - x₁) * Re Φ_L(1)| ≤ E_sharp(L, x₁) + E_sharp(L, x₂) + 2 B`.
-/
theorem hann_diff_explicit_formula_abs_le {L x₁ x₂ B : ℝ} (hL : 0 < L) (hL1 : L ≤ 1)
    (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂)
    (hB : ∀ T : ℝ, 1 ≤ T → zetaZeroDiffSum L x₁ x₂ T ≤ B) :
    |(hannPsi L x₂ - hannPsi L x₁) -
        (x₂ - x₁) * (ExplicitPrimeAbundancy.hannLaplace L 1).re| ≤
      hannLeftLineBoundSharp L x₁ + hannLeftLineBoundSharp L x₂ + 2 * B := by
  have hx₁_pos : 0 < x₁ := by linarith
  have hx₂_pos : 0 < x₂ := by linarith
  obtain ⟨C, hC_pos, hgood⟩ := ExplicitPrimeAbundancy.exists_good_height_and_logDeriv_bound
  choose Tseq hT_gt hT_lt hT_no hT_ld using hgood
  obtain ⟨hLdiff_bd, hZ_tend⟩ :=
    hann_diff_explicit_formula_tendsto hL hL1 hx₁ hx₂ hC_pos hT_gt hT_no hT_ld
  set Ldiff : ℂ := (1 / (2 * (π : ℂ))) *
    ∫ t : ℝ,
      (ExplicitPrimeAbundancy.hannIntegrand L x₂ (-(1 / 2 : ℂ) + (t : ℂ) * I) -
       ExplicitPrimeAbundancy.hannIntegrand L x₁ (-(1 / 2 : ℂ) + (t : ℂ) * I))
  set Zdiff : ℕ → ℂ := fun k ↦
    ∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip (Tseq k)).toFinset,
      (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
        (((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) * (ExplicitPrimeAbundancy.hannLaplace L ρ / ρ))
  have hZ_norm_le : ∀ k : ℕ, ‖Zdiff k‖ ≤ 2 * B := by
    intro k
    have hTk1 : 1 ≤ Tseq k := by linarith [hT_gt k]
    exact (norm_zero_diff_sum_le hL hx₁_pos hx₂_pos).trans (by linarith [hB (Tseq k) hTk1])
  have hlim_norm :
      ‖((x₂ - x₁ : ℝ) : ℂ) * ExplicitPrimeAbundancy.hannLaplace L 1 + Ldiff -
          ((hannPsi L x₂ - hannPsi L x₁ : ℝ) : ℂ)‖ ≤ 2 * B :=
    le_of_tendsto hZ_tend.norm (Filter.Eventually.of_forall hZ_norm_le)
  have hre_id :
      (((x₂ - x₁ : ℝ) : ℂ) * ExplicitPrimeAbundancy.hannLaplace L 1 + Ldiff -
          ((hannPsi L x₂ - hannPsi L x₁ : ℝ) : ℂ)).re =
        (x₂ - x₁) * (ExplicitPrimeAbundancy.hannLaplace L 1).re + Ldiff.re -
          (hannPsi L x₂ - hannPsi L x₁) := by
    simp [Complex.mul_re]
  have hre_abs :
      |(x₂ - x₁) * (ExplicitPrimeAbundancy.hannLaplace L 1).re + Ldiff.re -
          (hannPsi L x₂ - hannPsi L x₁)| ≤ 2 * B := by
    rw [← hre_id]
    exact (Complex.abs_re_le_norm _).trans hlim_norm
  have hLdiff_re : |Ldiff.re| ≤ hannLeftLineBoundSharp L x₁ + hannLeftLineBoundSharp L x₂ :=
    (Complex.abs_re_le_norm Ldiff).trans hLdiff_bd
  rw [abs_le] at hre_abs hLdiff_re ⊢
  constructor <;> linarith

/-! ### 4. Integral Cancellation and RH Three-Band Zero-Sum Bound -/

/-- For any nonzero complex `ρ` with `Re ρ = 1 / 2` and real `0 < x₁ ≤ x₂`,
`‖(x₂^ρ - x₁^ρ) / ρ‖ ≤ (x₂ - x₁) / √x₁`. -/
theorem norm_cpow_sub_cpow_div_le {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ ≤ x₂)
    {ρ : ℂ} (hρ0 : ρ ≠ 0) (hre : ρ.re = 1 / 2) :
    ‖((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) / ρ‖ ≤ (x₂ - x₁) / Real.sqrt x₁ := by
  have hftc : ((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) / ρ = ∫ t in x₁..x₂, (t : ℂ) ^ (ρ - 1) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ (t : ℂ) ^ ρ / ρ) (f' := fun t : ℝ ↦ (t : ℂ) ^ (ρ - 1))
      (fun t ht ↦ by
        rw [Set.uIcc_of_le hx₁₂] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le hx₁ ht.1
        have hd : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ ρ) (ρ * (t : ℂ) ^ (ρ - 1) * 1) t :=
          ((hasDerivAt_id (t : ℂ)).cpow_const (Or.inl (by simp [ht_pos]))).comp_ofReal
        have hd' := hd.div_const ρ
        rwa [mul_one, mul_div_cancel_left₀ _ hρ0] at hd')
      (ContinuousOn.intervalIntegrable fun t ht ↦ by
        rw [Set.uIcc_of_le hx₁₂] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le hx₁ ht.1
        have hcont : ContinuousAt (fun u : ℝ ↦ (u : ℂ) ^ (ρ - 1)) t :=
          ((hasDerivAt_id (t : ℂ)).cpow_const
            (Or.inl (by simp [ht_pos]))).comp_ofReal.continuousAt
        exact hcont.continuousWithinAt)
    rw [h]; ring
  rw [hftc]
  have hpt : ∀ t ∈ Set.uIoc x₁ x₂, ‖(t : ℂ) ^ (ρ - 1)‖ ≤ (Real.sqrt x₁)⁻¹ := by
    intro t ht
    rw [Set.uIoc_of_le hx₁₂] at ht
    have ht_pos : 0 < t := hx₁.trans ht.1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    simp only [sub_re, one_re, hre]
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ht_pos.le,
      ← Real.sqrt_eq_rpow]
    exact inv_anti₀ (Real.sqrt_pos.mpr hx₁) (Real.sqrt_le_sqrt ht.1.le)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_nonneg (sub_nonneg.mpr hx₁₂)] at hint
  calc ‖∫ t in x₁..x₂, (t : ℂ) ^ (ρ - 1)‖
      ≤ (Real.sqrt x₁)⁻¹ * (x₂ - x₁) := hint
    _ = (x₂ - x₁) / Real.sqrt x₁ := by ring

/-- Reciprocal-power zero sum `∑_{a < Im ρ ≤ b} m_ρ / (Im ρ)^p` over zeros of
`TauCeti.LFunctions.zetaEntireCompletion`. -/
noncomputable def zetaZeroPowSumDiff (p : ℕ) (a b : ℝ) : ℝ :=
  ∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip b).toFinset,
    if a < ρ.im ∧ ρ.im ≤ b then
      (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) / ρ.im ^ p
    else 0

private lemma zetaZeroCount_sub_eq_sum_diff {a t b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b) :
    (ExplicitPrimeAbundancy.zetaZeroCount t : ℝ) - (ExplicitPrimeAbundancy.zetaZeroCount a : ℝ) =
      ∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip b).toFinset,
        if a < ρ.im ∧ ρ.im ≤ t then
          (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ)
        else 0 := by
  set ξ := TauCeti.LFunctions.zetaEntireCompletion
  have hfin := ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip b
  set S : Finset ℂ := hfin.toFinset
  have hsub : ∀ u : ℝ, u ≤ b →
      (Function.support fun ρ : ℂ ↦ if 0 < ρ.im ∧ ρ.im ≤ u then
        analyticOrderNatAt ξ ρ else 0) ⊆ (S : Set ℂ) := by
    intro u hub ρ hρ
    simp only [Function.mem_support, ne_eq] at hρ
    split_ifs at hρ with hcond
    · rw [Finset.mem_coe, hfin.mem_toFinset]
      exact ⟨apply_eq_zero_of_analyticOrderNatAt_ne_zero hρ,
        by rw [abs_of_pos hcond.1]; exact hcond.2.trans hub⟩
    · exact (hρ rfl).elim
  rw [ExplicitPrimeAbundancy.zetaZeroCount_eq t, ExplicitPrimeAbundancy.zetaZeroCount_eq a,
    finsum_eq_sum_of_support_subset _ (hsub t htb),
    finsum_eq_sum_of_support_subset _ (hsub a (hat.trans htb))]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  by_cases h1 : a < ρ.im ∧ ρ.im ≤ t
  · have ht1 : 0 < ρ.im ∧ ρ.im ≤ t := ⟨lt_of_le_of_lt ha h1.1, h1.2⟩
    simp [h1, ht1, ξ]
  · by_cases h2 : 0 < ρ.im ∧ ρ.im ≤ a
    · have ht2 : 0 < ρ.im ∧ ρ.im ≤ t := ⟨h2.1, h2.2.trans hat⟩
      simp [h2, ht2, ξ]
    · have ht3 : ¬(0 < ρ.im ∧ ρ.im ≤ t) := fun h ↦ by
        rcases le_or_gt ρ.im a with hle | hgt
        · exact h2 ⟨h.1, hle⟩
        · exact h1 ⟨hgt, h.2⟩
      simp [h1, h2, ht3]

/-- Abel-summation upper bound on `∑_{a < γ ≤ b} m_ρ f(γ)` for nonincreasing `C^1` functions
`f : [a, b] → ℝ` (`f ≥ 0`) and `10 ≤ a ≤ b`. -/
theorem abel_zero_sum_le_diff {a b : ℝ} {f f' : ℝ → ℝ} (ha : 10 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Icc a b))
    (hf_b : 0 ≤ f b)
    (hf'_nonpos : ∀ t ∈ Icc a b, f' t ≤ 0) :
    (∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip b).toFinset,
        if a < ρ.im ∧ ρ.im ≤ b then
          (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) * f ρ.im
        else 0) ≤
      (∫ t in a..b, (Real.log (t / (2 * π)) / (2 * π)) * f t) +
        2 * (4 * Real.log a + 21) * f a + ∫ t in a..b, (4 / t) * f t := by
  set S : Finset ℂ := (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip b).toFinset
  set m : ℂ → ℝ := fun ρ ↦
    (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ)
  have hf_cont : ContinuousOn f (Icc a b) := fun t ht ↦
    (hf t ht).continuousAt.continuousWithinAt
  have hstep_int : ∀ γ : ℝ, a < γ → γ ≤ b →
      IntervalIntegrable (fun t : ℝ ↦ if γ ≤ t then -f' t else 0) volume a b ∧
        f γ = f b + ∫ t in a..b, if γ ≤ t then -f' t else 0 := by
    intro γ hγ1 hγ2
    have hi_left :
        IntervalIntegrable (fun t : ℝ ↦ if γ ≤ t then -f' t else 0) volume a γ := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      change ∀ᵐ t ∂volume.restrict (uIoc a γ), _
      rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hγ1.le]
      have hne : ∀ᵐ t ∂volume, t ≠ γ := by rw [ae_iff]; simp
      filter_upwards [hne] with t ht hmem
      have hlt : t < γ := lt_of_le_of_ne hmem.2 ht
      simp [not_le.mpr hlt]
    have hi_right :
        IntervalIntegrable (fun t : ℝ ↦ if γ ≤ t then -f' t else 0) volume γ b := by
      have hcont_r : ContinuousOn (fun t : ℝ ↦ -f' t) (Icc γ b) :=
        hf'_cont.neg.mono (Icc_subset_Icc hγ1.le le_rfl)
      refine (hcont_r.intervalIntegrable_of_Icc hγ2).congr_ae ?_
      change ∀ᵐ t ∂volume.restrict (uIoc γ b), _
      rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hγ2]
      exact Filter.Eventually.of_forall fun t ht ↦ by simp [ht.1.le]
    refine ⟨hi_left.trans hi_right, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right]
    have hzero : ∫ t in a..γ, (if γ ≤ t then -f' t else 0) = 0 := by
      rw [← intervalIntegral.integral_zero (a := a) (b := γ)]
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ t ∂volume, t ≠ γ := by rw [ae_iff]; simp
      filter_upwards [hne] with t ht hmem
      rw [uIoc_of_le hγ1.le] at hmem
      have hlt : t < γ := lt_of_le_of_ne hmem.2 ht
      simp [not_le.mpr hlt]
    have hright : ∫ t in γ..b, (if γ ≤ t then -f' t else 0) = ∫ t in γ..b, -f' t := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_le hγ2] at ht
      simp [ht.1.le]
    have hftc : ∫ t in γ..b, -f' t = f γ - f b := by
      rw [intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ hf t (by rw [uIcc_of_le hγ2] at ht; exact ⟨hγ1.le.trans ht.1, ht.2⟩))
          ((hf'_cont.mono (Icc_subset_Icc hγ1.le le_rfl)).intervalIntegrable_of_Icc hγ2)]
      ring
    rw [hzero, zero_add, hright, hftc]
    ring
  have hint_term : ∀ ρ ∈ S,
      IntervalIntegrable
        (fun t : ℝ ↦ if a < ρ.im ∧ ρ.im ≤ b then
          m ρ * (if ρ.im ≤ t then -f' t else 0) else 0) volume a b := by
    intro ρ _
    by_cases hcond : a < ρ.im ∧ ρ.im ≤ b
    · simp only [hcond]
      exact (hstep_int ρ.im hcond.1 hcond.2).1.const_mul (m ρ)
    · simp only [hcond]
      exact intervalIntegrable_const
  have hstep_sum :
      (∑ ρ ∈ S, if a < ρ.im ∧ ρ.im ≤ b then m ρ * f ρ.im else 0) =
        ((ExplicitPrimeAbundancy.zetaZeroCount b : ℝ) -
            (ExplicitPrimeAbundancy.zetaZeroCount a : ℝ)) * f b +
          ∫ t in a..b, ((ExplicitPrimeAbundancy.zetaZeroCount t : ℝ) -
            (ExplicitPrimeAbundancy.zetaZeroCount a : ℝ)) * (-f' t) := by
    have h1 : (∑ ρ ∈ S, if a < ρ.im ∧ ρ.im ≤ b then m ρ * f ρ.im else 0) =
        (∑ ρ ∈ S, if a < ρ.im ∧ ρ.im ≤ b then m ρ * f b else 0) +
          ∑ ρ ∈ S, if a < ρ.im ∧ ρ.im ≤ b then
            ∫ t in a..b, m ρ * (if ρ.im ≤ t then -f' t else 0) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      split_ifs with hcond
      · rw [intervalIntegral.integral_const_mul, ← mul_add,
          (hstep_int ρ.im hcond.1 hcond.2).2]
      · simp
    rw [h1]
    have hfirst : (∑ ρ ∈ S, if a < ρ.im ∧ ρ.im ≤ b then m ρ * f b else 0) =
        ((ExplicitPrimeAbundancy.zetaZeroCount b : ℝ) -
          (ExplicitPrimeAbundancy.zetaZeroCount a : ℝ)) * f b := by
      rw [zetaZeroCount_sub_eq_sum_diff (by linarith) hab le_rfl, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      split_ifs <;> simp [m]
    have hsecond : (∑ ρ ∈ S, if a < ρ.im ∧ ρ.im ≤ b then
          ∫ t in a..b, m ρ * (if ρ.im ≤ t then -f' t else 0) else 0) =
        ∫ t in a..b, ((ExplicitPrimeAbundancy.zetaZeroCount t : ℝ) -
          (ExplicitPrimeAbundancy.zetaZeroCount a : ℝ)) * (-f' t) := by
      have hite : ∀ ρ ∈ S,
          (if a < ρ.im ∧ ρ.im ≤ b then
            ∫ t in a..b, m ρ * (if ρ.im ≤ t then -f' t else 0) else 0) =
          ∫ t in a..b, if a < ρ.im ∧ ρ.im ≤ b then
            m ρ * (if ρ.im ≤ t then -f' t else 0) else 0 := by
        intro ρ _; split_ifs <;> simp
      rw [Finset.sum_congr rfl hite, ← intervalIntegral.integral_finsetSum hint_term]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hab] at ht
      rw [zetaZeroCount_sub_eq_sum_diff (by linarith) ht.1 ht.2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      by_cases hlt : a < ρ.im ∧ ρ.im ≤ t
      · have hlb : a < ρ.im ∧ ρ.im ≤ b := ⟨hlt.1, hlt.2.trans ht.2⟩
        simp [hlt, hlb, m]
      · by_cases hlb : a < ρ.im ∧ ρ.im ≤ b
        · have hnot : ¬(ρ.im ≤ t) := fun hle ↦ hlt ⟨hlb.1, hle⟩
          simp [hlb, hnot]
        · simp [hlt, hlb]
    rw [hfirst, hsecond]
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ ((ExplicitPrimeAbundancy.zetaZeroCount t : ℝ) -
        (ExplicitPrimeAbundancy.zetaZeroCount a : ℝ)) * (-f' t)) volume a b := by
    refine (IntervalIntegrable.sum S hint_term).congr fun t ht ↦ ?_
    rw [uIoc_of_le hab] at ht
    rw [Finset.sum_apply, zetaZeroCount_sub_eq_sum_diff (by linarith) ht.1.le ht.2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    by_cases hlt : a < ρ.im ∧ ρ.im ≤ t
    · have hlb : a < ρ.im ∧ ρ.im ≤ b := ⟨hlt.1, hlt.2.trans ht.2⟩
      simp [hlt, hlb, m]
    · by_cases hlb : a < ρ.im ∧ ρ.im ≤ b
      · have hnot : ¬(ρ.im ≤ t) := fun hle ↦ hlt ⟨hlb.1, hle⟩
        simp [hlb, hnot]
      · simp [hlt, hlb]
  set M : ℝ → ℝ := fun t ↦ (t / (2 * π)) * Real.log (t / (2 * π)) - t / (2 * π) + 7 / 8
  set G : ℝ → ℝ := fun t ↦ (M t - M a) + (4 * Real.log t + 21) + (4 * Real.log a + 21)
  have hM_deriv : ∀ t ∈ Icc a b, HasDerivAt M (Real.log (t / (2 * π)) / (2 * π)) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have h2pi_ne : (2 * π : ℝ) ≠ 0 := by positivity
    have hdiv : HasDerivAt (fun s : ℝ ↦ s / (2 * π)) (1 / (2 * π)) t :=
      (hasDerivAt_id t).div_const (2 * π)
    have hlog :
        HasDerivAt (fun s : ℝ ↦ Real.log (s / (2 * π))) ((1 / (2 * π)) / (t / (2 * π))) t :=
      hdiv.log (div_pos ht_pos (by positivity)).ne'
    have hprod := hdiv.mul hlog
    have hsub := (hprod.sub hdiv).add_const (7 / 8 : ℝ)
    convert hsub using 1
    field_simp [ht_pos.ne', h2pi_ne]
    ring
  have hG_deriv : ∀ t ∈ Icc a b,
      HasDerivAt G (Real.log (t / (2 * π)) / (2 * π) + 4 / t) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ ↦ M s - M a) (Real.log (t / (2 * π)) / (2 * π)) t :=
      (hM_deriv t ht).sub_const (M a)
    have h2 : HasDerivAt (fun s : ℝ ↦ 4 * Real.log s + 21) (4 / t) t := by
      have hl : HasDerivAt (fun s : ℝ ↦ 4 * Real.log s) (4 * t⁻¹) t :=
        (Real.hasDerivAt_log ht_pos.ne').const_mul 4
      convert hl.add_const (21 : ℝ) using 1
      ring
    exact (h1.add h2).add_const (4 * Real.log a + 21)
  have hN_le_G : ∀ t ∈ Icc a b,
      (ExplicitPrimeAbundancy.zetaZeroCount t : ℝ) -
        (ExplicitPrimeAbundancy.zetaZeroCount a : ℝ) ≤ G t := by
    intro t ht
    have hEt :=
      (abs_le.mp (ExplicitPrimeAbundancy.abs_zetaZeroCount_sub_main_le (T := t) (by linarith [ht.1]))).2
    have hEa :=
      (abs_le.mp (ExplicitPrimeAbundancy.abs_zetaZeroCount_sub_main_le (T := a) ha)).1
    simp only [G, M] at *
    linarith
  have hG_cont : ContinuousOn G (Icc a b) := fun t ht ↦
    (hG_deriv t ht).continuousAt.continuousWithinAt
  have hG'_cont :
      ContinuousOn (fun t : ℝ ↦ Real.log (t / (2 * π)) / (2 * π) + 4 / t) (Icc a b) := by
    refine ContinuousOn.add ?_ ?_
    · refine (ContinuousOn.log ?_ fun t ht ↦
        (div_pos (by linarith [ht.1]) (by positivity)).ne').div_const _
      exact continuousOn_id.div_const _
    · exact continuousOn_const.div continuousOn_id fun t ht ↦ by linarith [ht.1]
  have hint_G_f' : IntervalIntegrable (fun t : ℝ ↦ G t * (-f' t)) volume a b :=
    (hG_cont.mul hf'_cont.neg).intervalIntegrable_of_Icc hab
  have hint_mono :
      ∫ t in a..b, ((ExplicitPrimeAbundancy.zetaZeroCount t : ℝ) -
          (ExplicitPrimeAbundancy.zetaZeroCount a : ℝ)) * (-f' t) ≤
        ∫ t in a..b, G t * (-f' t) := by
    refine intervalIntegral.integral_mono_on hab hint_lhs hint_G_f' fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_right (hN_le_G t ht) (by linarith [hf'_nonpos t ht])
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := G) (u' := fun t : ℝ ↦ Real.log (t / (2 * π)) / (2 * π) + 4 / t)
    (v := f) (v' := f')
    (by rwa [uIcc_of_le hab])
    (by rwa [uIcc_of_le hab])
    (fun t ht ↦
      hG_deriv t (by rw [min_eq_left hab, max_eq_right hab] at ht; exact Ioo_subset_Icc_self ht))
    (fun t ht ↦
      hf t (by rw [min_eq_left hab, max_eq_right hab] at ht; exact Ioo_subset_Icc_self ht))
    (hG'_cont.intervalIntegrable_of_Icc hab)
    (hf'_cont.intervalIntegrable_of_Icc hab)
  have hGa : G a = 2 * (4 * Real.log a + 21) := by simp only [G]; ring
  have hint_G'_split :
      ∫ t in a..b, (Real.log (t / (2 * π)) / (2 * π) + 4 / t) * f t =
        (∫ t in a..b, (Real.log (t / (2 * π)) / (2 * π)) * f t) +
          ∫ t in a..b, (4 / t) * f t := by
    have h1 : IntervalIntegrable
        (fun t : ℝ ↦ (Real.log (t / (2 * π)) / (2 * π)) * f t) volume a b := by
      refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
      refine ContinuousOn.mul ?_ hf_cont
      exact (ContinuousOn.log (continuousOn_id.div_const _) fun t ht ↦
        (div_pos (by dsimp; linarith [ht.1]) (by positivity)).ne').div_const _
    have h2 : IntervalIntegrable (fun t : ℝ ↦ (4 / t) * f t) volume a b := by
      refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
      exact (continuousOn_const.div continuousOn_id fun t ht ↦ by dsimp; linarith [ht.1]).mul
        hf_cont
    rw [← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  have hneg : ∫ t in a..b, G t * (-f' t) = -(∫ t in a..b, G t * f' t) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  have hbd_b : ((ExplicitPrimeAbundancy.zetaZeroCount b : ℝ) -
      (ExplicitPrimeAbundancy.zetaZeroCount a : ℝ)) * f b ≤ G b * f b :=
    mul_le_mul_of_nonneg_right (hN_le_G b ⟨hab, le_rfl⟩) hf_b
  rw [hstep_sum]
  linarith [hbd_b, hint_mono, hibp, hGa, hint_G'_split, hneg]

/-- Abel-summation upper bound on `zetaZeroPowSumDiff 1 a b = ∑_{a < γ ≤ b} m_ρ / γ` for
`10 ≤ a ≤ b`. -/
theorem zetaZeroPowSumDiff_one_le {a b : ℝ} (ha : 10 ≤ a) (hab : a ≤ b) :
    zetaZeroPowSumDiff 1 a b ≤
      ((Real.log (b / (2 * π))) ^ 2 - (Real.log (a / (2 * π))) ^ 2) / (4 * π) +
        2 * (4 * Real.log a + 21) / a + 4 * (1 / a - 1 / b) := by
  have hb_pos : 0 < b := by linarith
  have habel := abel_zero_sum_le_diff ha hab (f := fun t ↦ 1 / t) (f' := fun t ↦ -1 / t ^ 2)
    (fun t ht ↦ by
      have ht0 : t ≠ 0 := by linarith [ht.1]
      simpa [one_div, neg_div] using hasDerivAt_inv ht0)
    (continuousOn_const.div (continuousOn_id.pow 2) fun t ht ↦ pow_ne_zero 2 (by linarith [ht.1]))
    (by positivity)
    (fun t ht ↦ by
      have ht_pos : 0 < t := by linarith [ht.1]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg t))
  have hlhs : zetaZeroPowSumDiff 1 a b =
      ∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip b).toFinset,
        if a < ρ.im ∧ ρ.im ≤ b then
          (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) * (1 / ρ.im)
        else 0 := by
    unfold zetaZeroPowSumDiff
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    split_ifs <;> simp [div_eq_mul_inv]
  have hint1 : ∫ t in a..b, (Real.log (t / (2 * π)) / (2 * π)) * (1 / t) =
      ((Real.log (b / (2 * π))) ^ 2 - (Real.log (a / (2 * π))) ^ 2) / (4 * π) := by
    have hderiv : ∀ t ∈ uIcc a b,
        HasDerivAt (fun s : ℝ ↦ (Real.log (s / (2 * π))) ^ 2 / (4 * π))
          ((Real.log (t / (2 * π)) / (2 * π)) * (1 / t)) t := by
      intro t ht
      rw [uIcc_of_le hab] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hdiv : HasDerivAt (fun s : ℝ ↦ s / (2 * π)) (1 / (2 * π)) t :=
        (hasDerivAt_id t).div_const (2 * π)
      have hl : HasDerivAt (fun s : ℝ ↦ Real.log (s / (2 * π)))
          ((1 / (2 * π)) / (t / (2 * π))) t :=
        hdiv.log (div_pos ht_pos (by positivity)).ne'
      have hsq : HasDerivAt (fun s : ℝ ↦ (Real.log (s / (2 * π))) ^ 2)
          (2 * Real.log (t / (2 * π)) ^ 1 * ((1 / (2 * π)) / (t / (2 * π)))) t := hl.pow 2
      convert hsq.div_const (4 * π) using 1
      have hpi : (π : ℝ) ≠ 0 := Real.pi_pos.ne'
      field_simp [ht_pos.ne', hpi]
      ring
    have hcont : ContinuousOn
        (fun t : ℝ ↦ (Real.log (t / (2 * π)) / (2 * π)) * (1 / t)) (Icc a b) := by
      refine ContinuousOn.mul ?_
        (continuousOn_const.div continuousOn_id fun t ht ↦ by dsimp; linarith [ht.1])
      exact (ContinuousOn.log (continuousOn_id.div_const _) fun t ht ↦
        (div_pos (by dsimp; linarith [ht.1]) (by positivity)).ne').div_const _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab)]
    ring
  have hint2 : ∫ t in a..b, (4 / t) * (1 / t) = 4 * (1 / a - 1 / b) := by
    have hderiv : ∀ t ∈ uIcc a b, HasDerivAt (fun s : ℝ ↦ -4 / s) ((4 / t) * (1 / t)) t := by
      intro t ht
      rw [uIcc_of_le hab] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h1 : HasDerivAt (fun s : ℝ ↦ (-4 : ℝ) * s⁻¹) ((-4 : ℝ) * -(t ^ 2)⁻¹) t :=
        (hasDerivAt_inv ht0).const_mul (-4)
      convert h1 using 1
      · ext s; ring
      · field_simp [ht0]
    have hcont : ContinuousOn (fun t : ℝ ↦ (4 / t) * (1 / t)) (Icc a b) :=
      (continuousOn_const.div continuousOn_id fun t ht ↦ by dsimp; linarith [ht.1]).mul
        (continuousOn_const.div continuousOn_id fun t ht ↦ by dsimp; linarith [ht.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab)]
    ring
  rw [hlhs]
  rw [hint1, hint2] at habel
  have hrhs : ((Real.log (b / (2 * π))) ^ 2 - (Real.log (a / (2 * π))) ^ 2) / (4 * π) +
      2 * (4 * Real.log a + 21) * (1 / a) + 4 * (1 / a - 1 / b) =
      ((Real.log (b / (2 * π))) ^ 2 - (Real.log (a / (2 * π))) ^ 2) / (4 * π) +
        2 * (4 * Real.log a + 21) / a + 4 * (1 / a - 1 / b) := by ring
  exact hrhs ▸ habel

/-- Uniform tail bound on `zetaZeroPowSumDiff 4 a b = ∑_{a < γ ≤ b} m_ρ / γ^4` independent of
`b` (`10 ≤ a ≤ b`). -/
theorem zetaZeroPowSumDiff_four_tail_le {a b : ℝ} (ha : 10 ≤ a) (hab : a ≤ b) :
    zetaZeroPowSumDiff 4 a b ≤
      (3 * Real.log (a / (2 * π)) + 1) / (18 * π * a ^ 3) + (8 * Real.log a + 43) / a ^ 4 := by
  have hb_pos : 0 < b := by linarith
  have habel := abel_zero_sum_le_diff ha hab (f := fun t ↦ 1 / t ^ 4) (f' := fun t ↦ -4 / t ^ 5)
    (fun t ht ↦ by
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h1 : HasDerivAt (fun s : ℝ ↦ (s ^ 4)⁻¹) (-(4 * t ^ 3) / (t ^ 4) ^ 2) t :=
        (hasDerivAt_pow 4 t).inv (pow_ne_zero 4 ht0)
      convert h1 using 1
      · ext s; simp [one_div]
      · field_simp [ht0])
    (continuousOn_const.div (continuousOn_id.pow 5) fun t ht ↦ pow_ne_zero 5 (by linarith [ht.1]))
    (by positivity)
    (fun t ht ↦ by
      have ht_pos : 0 < t := by linarith [ht.1]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg ht_pos.le 5))
  have hlhs : zetaZeroPowSumDiff 4 a b =
      ∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip b).toFinset,
        if a < ρ.im ∧ ρ.im ≤ b then
          (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) * (1 / ρ.im ^ 4)
        else 0 := by
    unfold zetaZeroPowSumDiff
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    split_ifs <;> simp [div_eq_mul_inv]
  have hint1 : ∫ t in a..b, (Real.log (t / (2 * π)) / (2 * π)) * (1 / t ^ 4) =
      ((3 * Real.log (a / (2 * π)) + 1) / a ^ 3 -
        (3 * Real.log (b / (2 * π)) + 1) / b ^ 3) / (18 * π) := by
    have hderiv : ∀ t ∈ uIcc a b,
        HasDerivAt (fun s : ℝ ↦ -(3 * Real.log (s / (2 * π)) + 1) / (18 * π * s ^ 3))
          ((Real.log (t / (2 * π)) / (2 * π)) * (1 / t ^ 4)) t := by
      intro t ht
      rw [uIcc_of_le hab] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hdiv : HasDerivAt (fun s : ℝ ↦ s / (2 * π)) (1 / (2 * π)) t :=
        (hasDerivAt_id t).div_const (2 * π)
      have hl : HasDerivAt (fun s : ℝ ↦ Real.log (s / (2 * π)))
          ((1 / (2 * π)) / (t / (2 * π))) t :=
        hdiv.log (div_pos ht_pos (by positivity)).ne'
      have hnum : HasDerivAt (fun s : ℝ ↦ -(3 * Real.log (s / (2 * π)) + 1))
          (-(3 * ((1 / (2 * π)) / (t / (2 * π))))) t :=
        ((hl.const_mul 3).add_const 1).neg
      have hden : HasDerivAt (fun s : ℝ ↦ 18 * π * s ^ 3) (18 * π * (3 * t ^ 2)) t :=
        (hasDerivAt_pow 3 t).const_mul (18 * π)
      have hq := hnum.div hden (mul_ne_zero (by positivity) (pow_ne_zero 3 ht_pos.ne'))
      convert hq using 1
      have hpi : (π : ℝ) ≠ 0 := Real.pi_pos.ne'
      field_simp [ht_pos.ne', hpi]
      ring
    have hcont : ContinuousOn
        (fun t : ℝ ↦ (Real.log (t / (2 * π)) / (2 * π)) * (1 / t ^ 4)) (Icc a b) := by
      refine ContinuousOn.mul ?_ (continuousOn_const.div (continuousOn_id.pow 4)
        fun t ht ↦ pow_ne_zero 4 (by linarith [ht.1]))
      exact (ContinuousOn.log (continuousOn_id.div_const _) fun t ht ↦
        (div_pos (by dsimp; linarith [ht.1]) (by positivity)).ne').div_const _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab)]
    have hpi : (π : ℝ) ≠ 0 := Real.pi_pos.ne'
    have ha0 : a ≠ 0 := by linarith
    have hb0 : b ≠ 0 := by linarith
    field_simp [hpi, ha0, hb0]
    ring
  have hint2 : ∫ t in a..b, (4 / t) * (1 / t ^ 4) = 1 / a ^ 4 - 1 / b ^ 4 := by
    have hderiv : ∀ t ∈ uIcc a b,
        HasDerivAt (fun s : ℝ ↦ -(1 / s ^ 4)) ((4 / t) * (1 / t ^ 4)) t := by
      intro t ht
      rw [uIcc_of_le hab] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h1 : HasDerivAt (fun s : ℝ ↦ -((s ^ 4)⁻¹)) (-(-(4 * t ^ 3) / (t ^ 4) ^ 2)) t :=
        ((hasDerivAt_pow 4 t).inv (pow_ne_zero 4 ht0)).neg
      convert h1 using 1
      · ext s; simp [one_div]
      · field_simp [ht0]
    have hcont : ContinuousOn (fun t : ℝ ↦ (4 / t) * (1 / t ^ 4)) (Icc a b) :=
      (continuousOn_const.div continuousOn_id fun t ht ↦ by dsimp; linarith [ht.1]).mul
        (continuousOn_const.div (continuousOn_id.pow 4) fun t ht ↦
          pow_ne_zero 4 (by linarith [ht.1]))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab)]
    ring
  rw [← hlhs] at habel
  rw [hint1, hint2] at habel
  have hb_gt : 1 ≤ b / (2 * π) := by
    rw [one_le_div (by positivity)]
    linarith [Real.pi_lt_d2]
  have hlogb_nn : 0 ≤ Real.log (b / (2 * π)) := Real.log_nonneg hb_gt
  have hcoeff_eq :
      ((3 * Real.log (a / (2 * π)) + 1) / a ^ 3 - (3 * Real.log (b / (2 * π)) + 1) / b ^ 3) /
          (18 * π) +
        2 * (4 * Real.log a + 21) * (1 / a ^ 4) + (1 / a ^ 4 - 1 / b ^ 4) =
        (3 * Real.log (a / (2 * π)) + 1) / (18 * π * a ^ 3) + (8 * Real.log a + 43) / a ^ 4 -
          ((3 * Real.log (b / (2 * π)) + 1) / (18 * π * b ^ 3) + 1 / b ^ 4) := by
    have ha0 : a ≠ 0 := by linarith
    field_simp [Real.pi_pos.ne', ha0, hb_pos.ne']
    ring
  have hdrop : 0 ≤ (3 * Real.log (b / (2 * π)) + 1) / (18 * π * b ^ 3) + 1 / b ^ 4 := by positivity
  linarith

/-- Under `RiemannHypothesis`, three-band decomposition of `zetaZeroDiffSum L x₁ x₂ T` splitting at
heights `Y₁ ≥ 10` and `Y₂ > 2π / L` (with `Y₁ ≤ Y₂`). -/
theorem zetaZeroDiffSum_le_three_bands_of_rh (hRH : RiemannHypothesis) {L x₁ x₂ Y₁ Y₂ T : ℝ}
    (hL : 0 < L) (hx₁ : 1 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hY₁ : 10 ≤ Y₁) (hY₁₂ : Y₁ ≤ Y₂)
    (hω : 2 * π / L < Y₂) :
    let Tmax : ℝ := max Y₂ T
    zetaZeroDiffSum L x₁ x₂ T ≤
      ((x₂ - x₁) / Real.sqrt x₁) * (ExplicitPrimeAbundancy.zetaZeroCount Y₁ : ℝ) +
      (Real.sqrt x₁ + Real.sqrt x₂) * zetaZeroPowSumDiff 1 Y₁ Y₂ +
      (Real.sqrt x₁ + Real.sqrt x₂) *
        ((8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * Y₂)) ^ 2)) *
        zetaZeroPowSumDiff 4 Y₂ Tmax := by
  classical
  set ξ := TauCeti.LFunctions.zetaEntireCompletion
  set Tmax : ℝ := max Y₂ T
  have hx₁_pos : 0 < x₁ := by linarith
  have hx₂_pos : 0 < x₂ := by linarith
  have hY₁_pos : 0 < Y₁ := by linarith
  have hY₂_pos : 0 < Y₂ := by linarith
  have hT_le : T ≤ Tmax := le_max_right Y₂ T
  have hY₂_le : Y₂ ≤ Tmax := le_max_left Y₂ T
  have hfin := ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip Tmax
  set S : Finset ℂ := hfin.toFinset
  have hsub_diff :
      (Function.support fun ρ : ℂ ↦ if 0 < ρ.im ∧ ρ.im ≤ T then
        (analyticOrderNatAt ξ ρ : ℝ) *
          ‖((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) / ρ‖ *
          ‖ExplicitPrimeAbundancy.hannLaplace L ρ‖
        else 0) ⊆ (S : Set ℂ) := by
    intro ρ hρ
    rw [Function.mem_support, ne_eq] at hρ
    split_ifs at hρ with hcond
    · have hord_ne : analyticOrderNatAt ξ ρ ≠ 0 := by
        intro h0; apply hρ; simp [h0]
      have hξ0 : ξ ρ = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hord_ne
      rw [Finset.mem_coe, hfin.mem_toFinset]
      exact ⟨hξ0, by rw [abs_of_pos hcond.1]; exact hcond.2.trans hT_le⟩
    · exact (hρ rfl).elim
  have hsub_cnt :
      (Function.support fun ρ : ℂ ↦ if 0 < ρ.im ∧ ρ.im ≤ Y₁ then
        analyticOrderNatAt ξ ρ else 0) ⊆ (S : Set ℂ) := by
    intro ρ hρ
    rw [Function.mem_support, ne_eq] at hρ
    split_ifs at hρ with hcond
    · have hξ0 : ξ ρ = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hρ
      rw [Finset.mem_coe, hfin.mem_toFinset]
      exact ⟨hξ0, by rw [abs_of_pos hcond.1]; exact hcond.2.trans (hY₁₂.trans hY₂_le)⟩
    · exact (hρ rfl).elim
  have hdiff_eq : zetaZeroDiffSum L x₁ x₂ T =
      ∑ ρ ∈ S, if 0 < ρ.im ∧ ρ.im ≤ T then
        (analyticOrderNatAt ξ ρ : ℝ) *
          ‖((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) / ρ‖ *
          ‖ExplicitPrimeAbundancy.hannLaplace L ρ‖
        else 0 := by
    unfold zetaZeroDiffSum
    exact finsum_eq_sum_of_support_subset _ hsub_diff
  have hcnt_eq : (ExplicitPrimeAbundancy.zetaZeroCount Y₁ : ℝ) =
      ∑ ρ ∈ S, if 0 < ρ.im ∧ ρ.im ≤ Y₁ then (analyticOrderNatAt ξ ρ : ℝ) else 0 := by
    rw [ExplicitPrimeAbundancy.zetaZeroCount_eq, finsum_eq_sum_of_support_subset _ hsub_cnt,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    split_ifs <;> simp [ξ]
  have hp1_eq : zetaZeroPowSumDiff 1 Y₁ Y₂ =
      ∑ ρ ∈ S, if Y₁ < ρ.im ∧ ρ.im ≤ Y₂ then (analyticOrderNatAt ξ ρ : ℝ) / ρ.im ^ 1 else 0 := by
    unfold zetaZeroPowSumDiff
    have hfinY₂ := ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip Y₂
    have hsubY₂ : hfinY₂.toFinset ⊆ S := by
      intro ρ hρ
      rw [hfinY₂.mem_toFinset] at hρ
      rw [hfin.mem_toFinset]
      exact ⟨hρ.1, hρ.2.trans hY₂_le⟩
    rw [← Finset.sum_subset hsubY₂]
    intro ρ hρS hnot
    rw [hfin.mem_toFinset] at hρS
    rw [hfinY₂.mem_toFinset] at hnot
    have hgt : Y₂ < |ρ.im| := lt_of_not_ge fun hle ↦ hnot ⟨hρS.1, hle⟩
    have hnot_cond : ¬(Y₁ < ρ.im ∧ ρ.im ≤ Y₂) := fun h ↦ by
      rw [abs_of_pos (hY₁_pos.trans h.1)] at hgt
      linarith
    simp [hnot_cond]
  have hp4_eq : zetaZeroPowSumDiff 4 Y₂ Tmax =
      ∑ ρ ∈ S, if Y₂ < ρ.im ∧ ρ.im ≤ Tmax then (analyticOrderNatAt ξ ρ : ℝ) / ρ.im ^ 4 else 0 :=
    rfl
  change zetaZeroDiffSum L x₁ x₂ T ≤
    ((x₂ - x₁) / Real.sqrt x₁) * (ExplicitPrimeAbundancy.zetaZeroCount Y₁ : ℝ) +
    (Real.sqrt x₁ + Real.sqrt x₂) * zetaZeroPowSumDiff 1 Y₁ Y₂ +
    (Real.sqrt x₁ + Real.sqrt x₂) *
      ((8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * Y₂)) ^ 2)) *
      zetaZeroPowSumDiff 4 Y₂ Tmax
  rw [hdiff_eq, hcnt_eq, hp1_eq, hp4_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ρ hρ ↦ ?_
  have hξ0 : ξ ρ = 0 := (hfin.mem_toFinset.mp hρ).1
  obtain ⟨hre0, hre1, hζ0⟩ := ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero hξ0
  have hre : ρ.re = 1 / 2 := riemannHypothesis_iff_strip.mp hRH ρ hre0 hre1 hζ0
  have hρ0 : ρ ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hre0; linarith
  have hΦ_le1 : ‖ExplicitPrimeAbundancy.hannLaplace L ρ‖ ≤ 1 :=
    ExplicitPrimeAbundancy.norm_hannLaplace_le_of_re_nonneg hL hre0.le
  have hnum_le : ‖(x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ‖ ≤ Real.sqrt x₁ + Real.sqrt x₂ := by
    have h1 : ‖(x₁ : ℂ) ^ ρ‖ = Real.sqrt x₁ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx₁_pos, hre, ← Real.sqrt_eq_rpow]
    have h2 : ‖(x₂ : ℂ) ^ ρ‖ = Real.sqrt x₂ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx₂_pos, hre, ← Real.sqrt_eq_rpow]
    calc ‖(x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ‖
        ≤ ‖(x₂ : ℂ) ^ ρ‖ + ‖(x₁ : ℂ) ^ ρ‖ := norm_sub_le _ _
      _ = Real.sqrt x₁ + Real.sqrt x₂ := by rw [h1, h2, add_comm]
  have hr_fac_nn : 0 ≤ (8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * Y₂)) ^ 2) := by
    have hratio : 2 * π / (L * Y₂) < 1 := by
      rw [div_lt_one (by positivity)]
      rw [div_lt_iff₀ hL] at hω
      linarith
    have h0 : 0 < 2 * π / (L * Y₂) := by positivity
    have hden : 0 < 1 - (2 * π / (L * Y₂)) ^ 2 := by nlinarith
    positivity
  have hiteT : ∀ {p : Prop} [Decidable p] {a b : ℝ}, p → (if p then a else b) = a :=
    fun h ↦ by simp [h]
  have hiteF : ∀ {p : Prop} [Decidable p] {a b : ℝ}, ¬ p → (if p then a else b) = b :=
    fun h ↦ by simp [h]
  by_cases hT : 0 < ρ.im ∧ ρ.im ≤ T
  · rw [hiteT hT]
    have hTmax : ρ.im ≤ Tmax := hT.2.trans hT_le
    by_cases h1 : ρ.im ≤ Y₁
    · have hc1 : 0 < ρ.im ∧ ρ.im ≤ Y₁ := ⟨hT.1, h1⟩
      have hc2 : ¬(Y₁ < ρ.im ∧ ρ.im ≤ Y₂) := fun h ↦ by linarith [h.1]
      have hc3 : ¬(Y₂ < ρ.im ∧ ρ.im ≤ Tmax) := fun h ↦ by linarith [h.1]
      rw [hiteT hc1, hiteF hc2, hiteF hc3, mul_zero, mul_zero, add_zero, add_zero]
      have hdiff_le := norm_cpow_sub_cpow_div_le hx₁_pos hx₁₂ hρ0 hre
      have hm_nn : 0 ≤ (analyticOrderNatAt ξ ρ : ℝ) := Nat.cast_nonneg _
      calc (analyticOrderNatAt ξ ρ : ℝ) * ‖((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) / ρ‖ *
              ‖ExplicitPrimeAbundancy.hannLaplace L ρ‖
          ≤ (analyticOrderNatAt ξ ρ : ℝ) * ((x₂ - x₁) / Real.sqrt x₁) * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hdiff_le hm_nn) hΦ_le1
              (norm_nonneg _) (mul_nonneg hm_nn (by positivity))
        _ = ((x₂ - x₁) / Real.sqrt x₁) * (analyticOrderNatAt ξ ρ : ℝ) := by ring
    · push Not at h1
      by_cases h2 : ρ.im ≤ Y₂
      · have hc1 : ¬(0 < ρ.im ∧ ρ.im ≤ Y₁) := fun h ↦ by linarith [h.2]
        have hc2 : Y₁ < ρ.im ∧ ρ.im ≤ Y₂ := ⟨h1, h2⟩
        have hc3 : ¬(Y₂ < ρ.im ∧ ρ.im ≤ Tmax) := fun h ↦ by linarith [h.1]
        rw [hiteF hc1, hiteT hc2, hiteF hc3, mul_zero, mul_zero, zero_add, add_zero, pow_one]
        have him_pos : 0 < ρ.im := hT.1
        have him_norm : ρ.im ≤ ‖ρ‖ := (le_abs_self ρ.im).trans (Complex.abs_im_le_norm ρ)
        have hdiv_le :
            ‖((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) / ρ‖ ≤ (Real.sqrt x₁ + Real.sqrt x₂) / ρ.im := by
          rw [norm_div]
          exact div_le_div₀ (by positivity) hnum_le him_pos him_norm
        have hm_nn : 0 ≤ (analyticOrderNatAt ξ ρ : ℝ) := Nat.cast_nonneg _
        calc (analyticOrderNatAt ξ ρ : ℝ) * ‖((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) / ρ‖ *
                ‖ExplicitPrimeAbundancy.hannLaplace L ρ‖
            ≤ (analyticOrderNatAt ξ ρ : ℝ) * ((Real.sqrt x₁ + Real.sqrt x₂) / ρ.im) * 1 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hdiv_le hm_nn) hΦ_le1
                (norm_nonneg _) (mul_nonneg hm_nn (by positivity))
          _ = (Real.sqrt x₁ + Real.sqrt x₂) * ((analyticOrderNatAt ξ ρ : ℝ) / ρ.im) := by ring
      · push Not at h2
        have hc1 : ¬(0 < ρ.im ∧ ρ.im ≤ Y₁) := fun h ↦ by linarith [h.2]
        have hc2 : ¬(Y₁ < ρ.im ∧ ρ.im ≤ Y₂) := fun h ↦ by linarith [h.2]
        have hc3 : Y₂ < ρ.im ∧ ρ.im ≤ Tmax := ⟨h2, hTmax⟩
        rw [hiteF hc1, hiteF hc2, hiteT hc3, mul_zero, mul_zero, zero_add, zero_add]
        have hdec := ExplicitPrimeAbundancy.norm_hannLaplace_div_le_four_pow hL hω hre0.le h2
        have hrew :
            ‖((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) / ρ‖ * ‖ExplicitPrimeAbundancy.hannLaplace L ρ‖ =
              ‖(x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ‖ * ‖ExplicitPrimeAbundancy.hannLaplace L ρ / ρ‖ := by
          rw [norm_div, norm_div]; ring
        have hm_nn : 0 ≤ (analyticOrderNatAt ξ ρ : ℝ) := Nat.cast_nonneg _
        calc (analyticOrderNatAt ξ ρ : ℝ) * ‖((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) / ρ‖ *
                ‖ExplicitPrimeAbundancy.hannLaplace L ρ‖
            = (analyticOrderNatAt ξ ρ : ℝ) *
                (‖(x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ‖ *
                  ‖ExplicitPrimeAbundancy.hannLaplace L ρ / ρ‖) := by
              rw [mul_assoc, hrew]
          _ ≤ (analyticOrderNatAt ξ ρ : ℝ) *
                ((Real.sqrt x₁ + Real.sqrt x₂) *
                  (((8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * Y₂)) ^ 2)) / ρ.im ^ 4)) := by
              refine mul_le_mul_of_nonneg_left ?_ hm_nn
              exact mul_le_mul hnum_le hdec (norm_nonneg _) (by positivity)
          _ = (Real.sqrt x₁ + Real.sqrt x₂) *
                ((8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * Y₂)) ^ 2)) *
                ((analyticOrderNatAt ξ ρ : ℝ) / ρ.im ^ 4) := by ring
  · rw [hiteF hT]
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · refine mul_nonneg (div_nonneg (sub_nonneg.mpr hx₁₂) (Real.sqrt_nonneg _)) ?_
      split_ifs
      · exact Nat.cast_nonneg _
      · exact le_rfl
    · refine mul_nonneg (by positivity) ?_
      split_ifs with h
      · exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (hY₁_pos.trans h.1).le 1)
      · exact le_rfl
    · refine mul_nonneg (mul_nonneg (by positivity) hr_fac_nn) ?_
      split_ifs with h
      · exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (hY₂_pos.trans h.1).le 4)
      · exact le_rfl

end MathPapers.CramerPrimeGaps
