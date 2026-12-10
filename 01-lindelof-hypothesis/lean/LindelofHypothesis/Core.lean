module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_1.LindelofMu
public import PaperLib.NumberTheory.RiemannHypothesis.ConditionalBounds
public import PaperLib.NumberTheory.RiemannHypothesis.Lindelof
public import PaperLib.NumberTheory.RiemannHypothesis.Littlewood

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.RiemannHypothesis.Generalized

/-!
# The Lindelöf Hypothesis: Unconditional Lower Bounds, Equivalences, and RH Consequences

This module develops the standalone conditional and unconditional theory of the Lindelöf growth
exponent `Lindelof.lindelofMu riemannZeta` and the classical `LindelofHypothesis` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), strictly independent of any unproved or
external `megatheorem` axioms:

1. **Unconditional functional-equation lower bound (`exists_norm_chi_factor_ge`):** Stirling and
   complex-cosine cancellation give `c * (1 + |s.im|) ^ (s.re - 1 / 2) ≤ ‖χ(s)‖` for `1 / 2 ≤ s.re ≤ B`
   and `1 ≤ |s.im|`.
2. **Unconditional non-decay and sharp lower bound for `μ_ζ`:** For every `σ : ℝ`, `riemannZeta`
   cannot have vertical-line order strictly below `max 0 (1 / 2 - σ)` (via Phragmén–Lindelöf strip
   interpolation to `σ = 2` on the right and the functional equation on the left), hence
   `max 0 (1 / 2 - σ) ≤ Lindelof.lindelofMu riemannZeta σ`.
3. **Three-way equivalence (`lindelofHypothesis_iff_lindelofMu_eq_max`):**
   `LindelofHypothesis ↔ Lindelof.lindelofMu riemannZeta (1 / 2) = 0 ↔ ∀ σ : ℝ, Lindelof.lindelofMu riemannZeta σ = max 0 (1 / 2 - σ)`.
4. **Conditional consequences under `RiemannHypothesis`:** Exact evaluation
   `Lindelof.lindelofMu riemannZeta σ = max 0 (1 / 2 - σ)` on all of `ℝ`, Cauchy upper bounds on
   `iteratedDeriv n riemannZeta` for every `n : ℕ`, exact reciprocal growth exponent
   `Lindelof.lindelofMu (fun s ↦ (riemannZeta s)⁻¹) σ = 0` for `1 / 2 < σ`, Hardy `Z`-function
   and continuous/even moment bounds, and Borel–Carathéodory sub-logarithmic bounds for
   `logDeriv riemannZeta`.
-/

public section

open Asymptotics Complex Filter MeasureTheory Metric Real Set
open scoped ComplexConjugate Topology

namespace MathPapers.LindelofHypothesis

/-! ### 1. Analyticity and Strip Growth Prerequisites for `riemannZeta` -/

private lemma riemannZeta_differentiableOn_large_im (a : ℝ) :
    ∃ T_p : ℝ, 1 ≤ T_p ∧ DifferentiableOn ℂ riemannZeta {z : ℂ | a < z.re ∧ T_p < |z.im|} := by
  refine ⟨1, le_rfl, fun z hz ↦ ?_⟩
  have hne : z ≠ 1 := fun h ↦ by
    have him : |z.im| = 0 := by simp [h]
    linarith [hz.2]
  exact (differentiableAt_riemannZeta hne).differentiableWithinAt

private lemma riemannZeta_strip_poly (σ₁ σ₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ ξ : ℝ, 0 ≤ ξ ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ξ := by
  obtain ⟨C, A, hC, hA, hbd⟩ := RiemannZeta.exists_norm_riemannZeta_le_on_strip σ₁ σ₂
  refine ⟨C * 2 ^ A, by positivity, A, hA, 1, le_rfl, fun σ hσ t ht ↦ ?_⟩
  have h1t : (1 + |t|) ^ A ≤ 2 ^ A * |t| ^ A := by
    calc (1 + |t|) ^ A ≤ (2 * |t|) ^ A := Real.rpow_le_rpow (by positivity) (by linarith) hA
      _ = 2 ^ A * |t| ^ A := Real.mul_rpow zero_le_two (abs_nonneg t)
  have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
  have him : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  have hs := hbd ((σ : ℂ) + (t : ℂ) * Complex.I) (by rw [hre]; exact hσ.1)
    (by rw [hre]; exact hσ.2) (by rw [him]; exact ht)
  rw [him] at hs
  calc ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ A := hs
    _ ≤ C * (2 ^ A * |t| ^ A) := mul_le_mul_of_nonneg_left h1t hC.le
    _ = (C * 2 ^ A) * |t| ^ A := by ring

/-! ### 2. Unconditional Lower Bound for the Functional-Equation Factor `χ(s)` -/

/-- Unconditional lower bound on the functional-equation factor
`2 * (2π)^{-s} * Γ(s) * cos(π s / 2)` for `1 / 2 ≤ Re(s) ≤ B` and `1 ≤ |Im(s)|`. -/
theorem exists_norm_chi_factor_ge {B : ℝ} (hB : (1 / 2 : ℝ) ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ B → 1 ≤ |s.im| →
      c * (1 + |s.im|) ^ (s.re - 1 / 2) ≤
        ‖(2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
          Complex.cos ((Real.pi : ℂ) * s / 2)‖ := by
  obtain ⟨c₁, _, hc₁, _, hst⟩ := RiemannZeta.exists_stirling_bounds_on_strip (B := B) (by linarith)
  have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  refine ⟨(2 * Real.pi) ^ (-B) * c₁ / 2, by positivity, fun s hs_lo hs_hi him ↦ ?_⟩
  have hGamma := (hst s (by linarith) hs_hi).1
  have h2pi : (2 * Real.pi) ^ (-B) ≤ ‖(2 * (Real.pi : ℂ)) ^ (-s)‖ := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
    exact Real.rpow_le_rpow_of_exponent_le h2pi_ge1 (by linarith)
  have hcos : (1 / 4 : ℝ) * Real.exp (Real.pi * |s.im| / 2) ≤
      ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ := by
    rw [Complex.cos, norm_div, Complex.norm_ofNat]
    have him1 : ((Real.pi : ℂ) * s / 2 * Complex.I).re = -(Real.pi * s.im / 2) := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    have him2 : (-((Real.pi : ℂ) * s / 2) * Complex.I).re = Real.pi * s.im / 2 := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    have hexp_diff :
        (Real.exp (Real.pi * |s.im| / 2) - Real.exp (-(Real.pi * |s.im| / 2))) / 2 ≤
          ‖Complex.exp ((Real.pi : ℂ) * s / 2 * Complex.I) +
              Complex.exp (-((Real.pi : ℂ) * s / 2) * Complex.I)‖ / 2 := by
      gcongr
      rcases le_total 0 s.im with hnn | hnp
      · have hrev := norm_sub_norm_le
          (Complex.exp (-((Real.pi : ℂ) * s / 2) * Complex.I))
          (-Complex.exp ((Real.pi : ℂ) * s / 2 * Complex.I))
        rw [sub_neg_eq_add, add_comm, norm_neg, Complex.norm_exp, Complex.norm_exp,
          him2, him1] at hrev
        rw [abs_of_nonneg hnn]
        exact hrev
      · have hrev := norm_sub_norm_le
          (Complex.exp ((Real.pi : ℂ) * s / 2 * Complex.I))
          (-Complex.exp (-((Real.pi : ℂ) * s / 2) * Complex.I))
        rw [sub_neg_eq_add, norm_neg, Complex.norm_exp, Complex.norm_exp,
          him1, him2] at hrev
        rw [abs_of_nonpos hnp, show Real.pi * (-s.im) / 2 = -(Real.pi * s.im / 2) by ring,
          show -(-(Real.pi * s.im / 2)) = Real.pi * s.im / 2 by ring]
        exact hrev
    have hexp_small : Real.exp (-(Real.pi * |s.im| / 2)) ≤
        (1 / 2 : ℝ) * Real.exp (Real.pi * |s.im| / 2) := by
      have harg : (1 : ℝ) ≤ Real.pi * |s.im| := by nlinarith [Real.two_le_pi]
      have hexp2 : (2 : ℝ) ≤ Real.exp (Real.pi * |s.im|) :=
        (by norm_num : (2 : ℝ) ≤ 1 + 1).trans ((Real.add_one_le_exp 1).trans (Real.exp_le_exp.mpr harg))
      have hmul : Real.exp (-(Real.pi * |s.im| / 2)) * 2 ≤
          Real.exp (-(Real.pi * |s.im| / 2)) * Real.exp (Real.pi * |s.im|) :=
        mul_le_mul_of_nonneg_left hexp2 (Real.exp_pos _).le
      rw [← Real.exp_add, show -(Real.pi * |s.im| / 2) + Real.pi * |s.im| = Real.pi * |s.im| / 2 by ring] at hmul
      linarith
    linarith
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  calc ((2 * Real.pi) ^ (-B) * c₁ / 2) * (1 + |s.im|) ^ (s.re - 1 / 2)
      = 2 * (2 * Real.pi) ^ (-B) *
          (c₁ * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-Real.pi * |s.im| / 2)) *
          ((1 / 4 : ℝ) * Real.exp (Real.pi * |s.im| / 2)) := by
          have hexp_cancel : Real.exp (-Real.pi * |s.im| / 2) * Real.exp (Real.pi * |s.im| / 2) = 1 := by
            rw [← Real.exp_add, show -Real.pi * |s.im| / 2 + Real.pi * |s.im| / 2 = 0 by ring, Real.exp_zero]
          calc ((2 * Real.pi) ^ (-B) * c₁ / 2) * (1 + |s.im|) ^ (s.re - 1 / 2)
              = ((2 * Real.pi) ^ (-B) * c₁ / 2) * (1 + |s.im|) ^ (s.re - 1 / 2) * 1 := (mul_one _).symm
            _ = ((2 * Real.pi) ^ (-B) * c₁ / 2) * (1 + |s.im|) ^ (s.re - 1 / 2) *
                  (Real.exp (-Real.pi * |s.im| / 2) * Real.exp (Real.pi * |s.im| / 2)) := by
                  rw [hexp_cancel]
            _ = 2 * (2 * Real.pi) ^ (-B) *
                  (c₁ * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-Real.pi * |s.im| / 2)) *
                  ((1 / 4 : ℝ) * Real.exp (Real.pi * |s.im| / 2)) := by ring
    _ ≤ 2 * ‖(2 * (Real.pi : ℂ)) ^ (-s)‖ * ‖Complex.Gamma s‖ *
          ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ := by gcongr

/-! ### 3. Unconditional Non-Decay and Sharp Lower Bound for `μ_ζ(σ)` -/

private lemma not_hasVerticalLineOrder_riemannZeta_of_two_le_of_lt_zero
    {σ k : ℝ} (hσ : 2 ≤ σ) (hk : k < 0) :
    ¬ Lindelof.HasVerticalLineOrder riemannZeta σ k := by
  rw [Lindelof.hasVerticalLineOrder_def]
  intro ⟨C, hC, T₀, hT₀, hbd⟩
  have hlim : Tendsto (fun t : ℝ ↦ C * t ^ k) Filter.atTop (𝓝 0) := by
    have hpow : Tendsto (fun t : ℝ ↦ t ^ (-(-k))) Filter.atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (neg_pos.mpr hk)
    simpa [neg_neg] using hpow.const_mul C
  obtain ⟨t, ht_lt, ht_ge⟩ := ((hlim.eventually_lt tendsto_const_nhds
    (by norm_num : (0 : ℝ) < 1 / 4)).and (eventually_ge_atTop (max T₀ 1))).exists
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ht_ge)
  have h1 := RiemannZeta.one_fourth_le_norm_riemannZeta_of_two_le_re
    (s := (σ : ℂ) + (t : ℂ) * Complex.I) (by simpa using hσ)
  have h2 := hbd t (by rw [abs_of_pos ht_pos]; exact (le_max_left _ _).trans ht_ge)
  rw [abs_of_pos ht_pos] at h2
  linarith

/-- Unconditionally, `riemannZeta` cannot have negative vertical-line order on any vertical line
`Re(s) = σ`. -/
theorem not_hasVerticalLineOrder_riemannZeta_of_lt_zero (σ k : ℝ) (hk : k < 0) :
    ¬ Lindelof.HasVerticalLineOrder riemannZeta σ k := by
  rcases le_or_gt (2 : ℝ) σ with hge | hlt
  · exact not_hasVerticalLineOrder_riemannZeta_of_two_le_of_lt_zero hge hk
  · intro h1
    have h2 : Lindelof.HasVerticalLineOrder riemannZeta 3 0 := by
      rw [Lindelof.hasVerticalLineOrder_def]
      refine ⟨3 / 2, by norm_num, 1, le_rfl, fun t _ ↦ ?_⟩
      have hbd := RiemannZeta.norm_riemannZeta_le_one_add_inv
        (s := ((3 : ℝ) : ℂ) + (t : ℂ) * Complex.I) (by simp)
      have hre : (((3 : ℝ) : ℂ) + (t : ℂ) * Complex.I).re = 3 := by simp
      rw [hre] at hbd
      norm_num at hbd
      have hpow0 : |t| ^ (0 : ℝ) = 1 := Real.rpow_zero _
      rw [hpow0, mul_one]
      exact hbd
    obtain ⟨T_p, hTp, hdiff⟩ := riemannZeta_differentiableOn_large_im (σ - 1)
    obtain ⟨Cp, _, ξp, _, Tp0, _, hbdp⟩ := riemannZeta_strip_poly σ 3
    have hσ3 : σ < 3 := by linarith
    obtain ⟨C, hC, T₀, hT₀, hstrip⟩ := Lindelof.exists_uniform_strip_bound_of_boundary_orders
      hσ3 (by linarith : 1 ≤ T_p + 1)
      (hdiff.mono fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2.2]⟩)
      (hdiff.continuousOn.mono fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2.2]⟩)
      (Lindelof.isBigO_exp_rpow_of_strip_poly_bound ⟨Cp, ξp, Tp0, hbdp⟩) h1 h2
    have h2mem : (2 : ℝ) ∈ Set.Icc σ 3 := ⟨hlt.le, by norm_num⟩
    have hexp_neg : ((3 - 2) * k + (2 - σ) * 0) / (3 - σ) < 0 := by
      rw [mul_zero, add_zero, show (3 - 2 : ℝ) * k = k by ring]
      exact div_neg_of_neg_of_pos hk (sub_pos.mpr hσ3)
    have hord2 : Lindelof.HasVerticalLineOrder riemannZeta 2
        (((3 - 2) * k + (2 - σ) * 0) / (3 - σ)) := by
      rw [Lindelof.hasVerticalLineOrder_def]
      exact ⟨C, hC, T₀, (le_max_left 1 (T_p + 1)).trans hT₀, fun t ht ↦ hstrip 2 h2mem t ht⟩
    exact not_hasVerticalLineOrder_riemannZeta_of_two_le_of_lt_zero le_rfl hexp_neg hord2

/-- Unconditionally, for `σ < 1 / 2`, `riemannZeta` cannot have vertical-line order strictly below
`1 / 2 - σ`. -/
theorem not_hasVerticalLineOrder_riemannZeta_of_lt_half_sub {σ k : ℝ} (hσ : σ < 1 / 2)
    (hk : k < 1 / 2 - σ) :
    ¬ Lindelof.HasVerticalLineOrder riemannZeta σ k := by
  rw [Lindelof.hasVerticalLineOrder_def]
  intro ⟨C, hC, T₀, hT₀, hbd⟩
  obtain ⟨c, hc, hχ⟩ := exists_norm_chi_factor_ge (B := 1 - σ) (by linarith)
  have hord_right : Lindelof.HasVerticalLineOrder riemannZeta (1 - σ) (k - (1 / 2 - σ)) := by
    rw [Lindelof.hasVerticalLineOrder_def]
    refine ⟨C / c, div_pos hC hc, max T₀ 1, le_max_right _ _, fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ |t| := (le_max_right _ _).trans ht
    have ht0 : T₀ ≤ |t| := (le_max_left _ _).trans ht
    have ht_pos : 0 < |t| := by linarith
    set s : ℂ := ((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I
    have hs_re : s.re = 1 - σ := by simp [s]
    have hs_im : |s.im| = |t| := by simp [s]
    have hs_not_neg : ∀ n : ℕ, s ≠ -n := fun n h ↦ by
      have hre := congrArg Complex.re h
      simp only [neg_re, natCast_re, hs_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hs_ne1 : s ≠ 1 := fun h ↦ by
      have him := congrArg Complex.im h
      simp only [s, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add, one_im, neg_eq_zero] at him
      rw [him, abs_zero] at ht1
      linarith
    have hfe := riemannZeta_one_sub hs_not_neg hs_ne1
    have h1s : 1 - s = (σ : ℂ) + (t : ℂ) * Complex.I := by
      simp only [s]
      push_cast
      ring
    rw [h1s] at hfe
    have hχ_s := hχ s (by rw [hs_re]; linarith) (by rw [hs_re]) (by rw [hs_im]; exact ht1)
    rw [hs_re, hs_im, show (1 - σ) - 1 / 2 = 1 / 2 - σ by ring] at hχ_s
    have hpow_le : |t| ^ (1 / 2 - σ) ≤ (1 + |t|) ^ (1 / 2 - σ) :=
      Real.rpow_le_rpow ht_pos.le (by linarith) (by linarith)
    have hlow : c * |t| ^ (1 / 2 - σ) ≤
        ‖(2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
          Complex.cos ((Real.pi : ℂ) * s / 2)‖ :=
      (mul_le_mul_of_nonneg_left hpow_le hc.le).trans hχ_s
    have hc_pos : 0 < c * |t| ^ (1 / 2 - σ) := mul_pos hc (Real.rpow_pos_of_pos ht_pos _)
    have hmul_le : (c * |t| ^ (1 / 2 - σ)) * ‖riemannZeta s‖ ≤ C * |t| ^ k := by
      calc (c * |t| ^ (1 / 2 - σ)) * ‖riemannZeta s‖
          ≤ ‖(2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
              Complex.cos ((Real.pi : ℂ) * s / 2)‖ * ‖riemannZeta s‖ :=
            mul_le_mul_of_nonneg_right hlow (norm_nonneg _)
        _ = ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by rw [← norm_mul, ← hfe]
        _ ≤ C * |t| ^ k := hbd t ht0
    have hdiv := (le_div_iff₀' hc_pos).mpr hmul_le
    have hs_eq : ((1 - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I = conj s := by
      apply Complex.ext <;> dsimp only [s] <;> simp
    have hnorm_conj : ‖riemannZeta (((1 - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ = ‖riemannZeta s‖ := by
      rw [hs_eq, riemannZeta_conj, Complex.norm_conj]
    rw [hnorm_conj]
    calc ‖riemannZeta s‖ ≤ (C * |t| ^ k) / (c * |t| ^ (1 / 2 - σ)) := hdiv
      _ = (C / c) * (|t| ^ k / |t| ^ (1 / 2 - σ)) := by ring
      _ = (C / c) * |t| ^ (k - (1 / 2 - σ)) := by rw [← Real.rpow_sub ht_pos]
  exact not_hasVerticalLineOrder_riemannZeta_of_lt_zero (1 - σ) (k - (1 / 2 - σ)) (by linarith) hord_right

/-- Unconditionally, `riemannZeta` cannot have vertical-line order strictly below
`max 0 (1 / 2 - σ)` at any abscissa `σ : ℝ`. -/
theorem not_hasVerticalLineOrder_riemannZeta_of_lt_max (σ k : ℝ) (hk : k < max 0 (1 / 2 - σ)) :
    ¬ Lindelof.HasVerticalLineOrder riemannZeta σ k := by
  rcases lt_max_iff.mp hk with hk0 | hkh
  · exact not_hasVerticalLineOrder_riemannZeta_of_lt_zero σ k hk0
  · rcases lt_or_ge σ (1 / 2) with hlt | hge
    · exact not_hasVerticalLineOrder_riemannZeta_of_lt_half_sub hlt hkh
    · exact not_hasVerticalLineOrder_riemannZeta_of_lt_zero σ k (by linarith)

/-- Unconditional sharp lower bound for the Lindelöf growth exponent across the entire plane:
`max 0 (1 / 2 - σ) ≤ Lindelof.lindelofMu riemannZeta σ` for every `σ : ℝ`. -/
theorem max_zero_half_sub_le_lindelofMu_riemannZeta (σ : ℝ) :
    max 0 (1 / 2 - σ) ≤ Lindelof.lindelofMu riemannZeta σ := by
  rw [Lindelof.lindelofMu_def]
  obtain ⟨C, hC, ξ, hξ, T₀, hT₀, hbd⟩ := riemannZeta_strip_poly σ σ
  have hne : {k : ℝ | 0 ≤ k ∧ Lindelof.HasVerticalLineOrder riemannZeta σ k}.Nonempty :=
    ⟨ξ, hξ, by
      rw [Lindelof.hasVerticalLineOrder_def]
      exact ⟨C, hC, T₀, hT₀, fun t ht ↦ hbd σ ⟨le_rfl, le_rfl⟩ t ht⟩⟩
  refine le_csInf hne fun k hk ↦ ?_
  by_contra hlt
  push Not at hlt
  exact not_hasVerticalLineOrder_riemannZeta_of_lt_max σ k hlt hk.2

/-! ### 4. Equivalences with `LindelofHypothesis` and Conditional Consequences of RH -/

/-- `LindelofHypothesis` holds if and only if `Lindelof.lindelofMu riemannZeta (1 / 2) = 0`. -/
theorem lindelofHypothesis_iff_lindelofMu_half_eq_zero :
    _root_.LindelofHypothesis ↔ Lindelof.lindelofMu riemannZeta (1 / 2) = 0 := by
  constructor
  · intro hLH
    refine le_antisymm ?_ (Lindelof.lindelofMu_nonneg riemannZeta (1 / 2))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨C, hC, T, hT, hbd⟩ := lindelofHypothesis_iff_exists_bound.mp hLH ε hε
    refine (Lindelof.lindelofMu_le_of_hasVerticalLineOrder hε.le (by
      rw [Lindelof.hasVerticalLineOrder_def]
      refine ⟨C, hC, T, hT, fun t ht ↦ ?_⟩
      rcases le_total 0 t with hnn | hnp
      · rw [abs_of_nonneg hnn] at ht ⊢
        have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
        simpa only [hcast] using hbd t ht
      · rw [abs_of_nonpos hnp] at ht ⊢
        have heven := norm_riemannZeta_add_neg_mul_I (1 / 2) (-t)
        rw [neg_neg] at heven
        have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
        rw [heven]
        simpa only [hcast] using hbd (-t) ht)).trans_eq (by ring)
  · intro hmu
    rw [lindelofHypothesis_iff_exists_bound]
    intro ε hε
    obtain ⟨C, hC, ξ, hξ, T₀, hT₀, hbd⟩ := riemannZeta_strip_poly (1 / 2) (1 / 2)
    have hfin : ∃ ξ ≥ 0, Lindelof.HasVerticalLineOrder riemannZeta (1 / 2) ξ :=
      ⟨ξ, hξ, by
        rw [Lindelof.hasVerticalLineOrder_def]
        exact ⟨C, hC, T₀, hT₀, fun t ht ↦ hbd (1 / 2) ⟨le_rfl, le_rfl⟩ t ht⟩⟩
    have hord := Lindelof.hasVerticalLineOrder_lindelofMu_add hε hfin
    rw [hmu, zero_add, Lindelof.hasVerticalLineOrder_def] at hord
    obtain ⟨C₁, hC₁, T₁, hT₁, hord_bd⟩ := hord
    refine ⟨C₁, hC₁, T₁, hT₁, fun t ht ↦ ?_⟩
    have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
    have habs : |t| = t := abs_of_nonneg (zero_le_one.trans (hT₁.trans ht))
    simpa only [hcast, habs] using hord_bd t (by rw [habs]; exact ht)

/-- `LindelofHypothesis` holds if and only if `Lindelof.lindelofMu riemannZeta σ = max 0 (1 / 2 - σ)`
for every real abscissa `σ : ℝ`. -/
theorem lindelofHypothesis_iff_lindelofMu_eq_max :
    _root_.LindelofHypothesis ↔
      ∀ σ : ℝ, Lindelof.lindelofMu riemannZeta σ = max 0 (1 / 2 - σ) := by
  constructor
  · intro hLH σ
    refine le_antisymm ?_ (max_zero_half_sub_le_lindelofMu_riemannZeta σ)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨C, hC, hbd⟩ := hLH.zeta_bound_of_le σ hε
    exact Lindelof.lindelofMu_le_of_hasVerticalLineOrder (by positivity) (by
      rw [Lindelof.hasVerticalLineOrder_def]
      exact ⟨C, hC, 2, by norm_num, fun t ht ↦ hbd le_rfl ht⟩)
  · intro h
    rw [lindelofHypothesis_iff_lindelofMu_half_eq_zero, h (1 / 2)]
    norm_num

/-- Conditional on `RiemannHypothesis`, `LindelofHypothesis` holds. -/
theorem lindelofHypothesis_of_rh (hRH : _root_.RiemannHypothesis) : _root_.LindelofHypothesis :=
  hRH.lindelofHypothesis

/-- Conditional on `RiemannHypothesis`, `LindelofHypothesisOn σ` holds for every `σ ≥ 1 / 2`. -/
theorem lindelofHypothesisOn_of_half_le_of_rh (hRH : _root_.RiemannHypothesis) {σ : ℝ}
    (hσ : 1 / 2 ≤ σ) :
    _root_.LindelofHypothesisOn σ :=
  hRH.lindelofHypothesisOn_of_half_le hσ

/-- Conditional on `RiemannHypothesis`, `Lindelof.lindelofMu riemannZeta σ = max 0 (1 / 2 - σ)`
for every `σ : ℝ`. -/
theorem lindelofMu_riemannZeta_eq_max_of_rh (hRH : _root_.RiemannHypothesis) (σ : ℝ) :
    Lindelof.lindelofMu riemannZeta σ = max 0 (1 / 2 - σ) :=
  lindelofHypothesis_iff_lindelofMu_eq_max.mp hRH.lindelofHypothesis σ

/-- Conditional on `RiemannHypothesis`, every derivative `iteratedDeriv n riemannZeta` satisfies
`Lindelof.lindelofMu (iteratedDeriv n riemannZeta) σ ≤ max 0 (1 / 2 - σ)` for every `σ : ℝ`. -/
theorem lindelofMu_iteratedDeriv_riemannZeta_le_max_of_rh (hRH : _root_.RiemannHypothesis)
    (n : ℕ) (σ : ℝ) :
    Lindelof.lindelofMu (iteratedDeriv n riemannZeta) σ ≤ max 0 (1 / 2 - σ) := by
  have hle := Lindelof.lindelofMu_iteratedDeriv_le (a := σ - 1) (f := riemannZeta)
    (riemannZeta_differentiableOn_large_im (σ - 1))
    (fun σ₁ σ₂ _ _ ↦ riemannZeta_strip_poly σ₁ σ₂) n (by linarith : σ - 1 < σ)
  simpa only [lindelofMu_riemannZeta_eq_max_of_rh hRH σ] using hle

/-- Conditional on `RiemannHypothesis`, uniform vertical-strip growth holds for every derivative
`iteratedDeriv n riemannZeta` with exponent `max 0 (1 / 2 - σ) + ε` on any compact strip
`[σ₁, σ₂]`. -/
theorem exists_uniform_iteratedDeriv_bound_of_rh (hRH : _root_.RiemannHypothesis) (n : ℕ)
    {σ₁ σ₂ ε : ℝ} (hσ : σ₁ ≤ σ₂) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        ‖iteratedDeriv n riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ (max 0 (1 / 2 - σ) + ε) := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := Lindelof.exists_uniform_strip_bound_iteratedDeriv_lindelofMu
    (a := σ₁ - 1) (f := riemannZeta) (riemannZeta_differentiableOn_large_im (σ₁ - 1))
    (fun a b _ _ ↦ riemannZeta_strip_poly a b) n (by linarith : σ₁ - 1 < σ₁) hσ hε
  refine ⟨C, hC, T₀, hT₀, fun σ hσm t ht ↦ ?_⟩
  simpa only [lindelofMu_riemannZeta_eq_max_of_rh hRH σ] using hbd σ hσm t ht

/-- Conditional on `RiemannHypothesis`, every derivative `iteratedDeriv n riemannZeta (1 / 2 + i t)`
is `O(|t| ^ ε)` along `Filter.cocompact ℝ` for every `ε > 0`. -/
theorem iteratedDeriv_critical_line_isBigO_of_rh (hRH : _root_.RiemannHypothesis) (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    (fun t : ℝ ↦ iteratedDeriv n riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))
      =O[Filter.cocompact ℝ] fun t : ℝ ↦ |t| ^ ε := by
  obtain ⟨C, hC, T₀, _, hbd⟩ :=
    exists_uniform_iteratedDeriv_bound_of_rh hRH n (σ₁ := 1 / 2) (σ₂ := 1 / 2) le_rfl hε
  rw [cocompact_eq_atBot_atTop, isBigO_sup]
  have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  constructor
  · rw [isBigO_iff]
    refine ⟨C, ?_⟩
    filter_upwards [eventually_le_atBot (-T₀)] with t ht
    have ht0 : T₀ ≤ -t := by linarith
    have habs : T₀ ≤ |t| := ht0.trans (neg_le_abs t)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) ε)]
    have h1 := hbd (1 / 2) ⟨le_rfl, le_rfl⟩ t habs
    simpa only [hcast, sub_self, max_self, zero_add] using h1
  · rw [isBigO_iff]
    refine ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop T₀] with t ht
    have habs : T₀ ≤ |t| := ht.trans (le_abs_self t)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) ε)]
    have h1 := hbd (1 / 2) ⟨le_rfl, le_rfl⟩ t habs
    simpa only [hcast, sub_self, max_self, zero_add] using h1

/-- Conditional on `RiemannHypothesis`, `(riemannZeta s)⁻¹` cannot have negative vertical-line order
along any vertical line `Re(s) = σ` with `1 / 2 < σ`. -/
theorem not_hasVerticalLineOrder_inv_riemannZeta_of_lt_zero_of_rh
    (hRH : _root_.RiemannHypothesis) {σ k : ℝ} (hσ : 1 / 2 < σ) (hk : k < 0) :
    ¬ Lindelof.HasVerticalLineOrder (fun s ↦ (riemannZeta s)⁻¹) σ k := by
  have hnot_ge2 : ∀ {σ₀ k₀ : ℝ}, 2 ≤ σ₀ → k₀ < 0 →
      ¬ Lindelof.HasVerticalLineOrder (fun s ↦ (riemannZeta s)⁻¹) σ₀ k₀ := by
    intro σ₀ k₀ hσ₀ hk₀ hord
    rw [Lindelof.hasVerticalLineOrder_def] at hord
    obtain ⟨C, hC, T₀, hT₀, hbd⟩ := hord
    have hlim : Tendsto (fun t : ℝ ↦ C * t ^ k₀) Filter.atTop (𝓝 0) := by
      have hpow : Tendsto (fun t : ℝ ↦ t ^ (-(-k₀))) Filter.atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (neg_pos.mpr hk₀)
      simpa [neg_neg] using hpow.const_mul C
    obtain ⟨t, ht_lt, ht_ge⟩ := ((hlim.eventually_lt tendsto_const_nhds
      (by norm_num : (0 : ℝ) < 1 / 2)).and (eventually_ge_atTop (max T₀ 1))).exists
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ht_ge)
    set s : ℂ := (σ₀ : ℂ) + (t : ℂ) * Complex.I
    have hs1 : 1 < s.re := by simp [s]; linarith
    have hzeta_le : ‖riemannZeta s‖ ≤ 2 := by
      have h1 := RiemannZeta.norm_riemannZeta_le_one_add_inv hs1
      have hsre : s.re = σ₀ := by simp [s]
      rw [hsre] at h1
      have hdiv : 1 / (σ₀ - 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      linarith
    have hinv_ge : (1 / 2 : ℝ) ≤ ‖(riemannZeta s)⁻¹‖ := by
      rw [norm_inv]
      have hne : ‖riemannZeta s‖ ≠ 0 := by
        have hpos : 1 / 4 ≤ ‖riemannZeta s‖ :=
          RiemannZeta.one_fourth_le_norm_riemannZeta_of_two_le_re (by simpa [s] using hσ₀)
        linarith
      rw [one_div, inv_le_inv₀ (by norm_num) (lt_of_le_of_ne (norm_nonneg _) hne.symm)]
      exact hzeta_le
    have h2 := hbd t (by rw [abs_of_pos ht_pos]; exact (le_max_left _ _).trans ht_ge)
    rw [abs_of_pos ht_pos] at h2
    linarith
  rcases le_or_gt (2 : ℝ) σ with hge | hlt
  · exact hnot_ge2 hge hk
  · intro h1
    have h2 : Lindelof.HasVerticalLineOrder (fun s ↦ (riemannZeta s)⁻¹) 3 0 := by
      rw [Lindelof.hasVerticalLineOrder_def]
      refine ⟨(riemannZeta (3 : ℝ)).re, ?_, 1, le_rfl, fun t _ ↦ ?_⟩
      · have hpos : (0 : ℝ) < (riemannZeta (3 : ℝ)).re := by
          have h14 := RiemannZeta.one_fourth_le_norm_riemannZeta_of_two_le_re
            (s := ((3 : ℝ) : ℂ)) (by simp; norm_num)
          have hle := RiemannZeta.norm_inv_riemannZeta_le_re_of_one_lt
            (s := ((3 : ℝ) : ℂ)) (by simp)
          have hinv_pos : 0 < ‖(riemannZeta ((3 : ℝ) : ℂ))⁻¹‖ := by
            rw [norm_inv, inv_pos]
            linarith
          exact lt_of_lt_of_le hinv_pos hle
        exact hpos
      · have hbd := RiemannZeta.norm_inv_riemannZeta_le_re_of_one_lt
          (s := (3 : ℂ) + (t : ℂ) * Complex.I) (by simp)
        have hre : ((3 : ℂ) + (t : ℂ) * Complex.I).re = 3 := by simp
        rw [hre] at hbd
        simpa [Real.rpow_zero] using hbd
    set U : Set ℂ := {z : ℂ | σ < z.re ∧ z.re < 3 ∧ 2 < |z.im|}
    have hdiff : DifferentiableOn ℂ (fun s ↦ (riemannZeta s)⁻¹) U := fun z hz ↦ by
      have hz1 : z ≠ 1 := fun h ↦ by
        have him : |z.im| = 0 := by simp [h]
        linarith [hz.2.2]
      have hdz := differentiableAt_riemannZeta hz1
      have hnz := riemannZeta_ne_zero_of_half_lt_re hRH (hσ.trans hz.1) hz1
      exact (hdz.inv hnz).differentiableWithinAt
    have hcont : ContinuousOn (fun s ↦ (riemannZeta s)⁻¹)
        {z : ℂ | σ ≤ z.re ∧ z.re ≤ 3 ∧ 2 ≤ |z.im|} := fun z hz ↦ by
      have hz1 : z ≠ 1 := fun h ↦ by
        have him : |z.im| = 0 := by simp [h]
        linarith [hz.2.2]
      have hdz := differentiableAt_riemannZeta hz1
      have hnz := riemannZeta_ne_zero_of_half_lt_re hRH (lt_of_lt_of_le hσ hz.1) hz1
      exact (hdz.inv hnz).continuousAt.continuousWithinAt
    obtain ⟨Cinv, _, hinv_bd⟩ := hRH.inv_zeta_bound_of_half_lt hσ zero_lt_one
    have hgrow := Lindelof.isBigO_exp_rpow_of_strip_poly_bound (f := fun s ↦ (riemannZeta s)⁻¹)
      (σ₁ := σ) (σ₂ := 3) (T_p := 2) ⟨Cinv, 1, 2, fun s hs t ht ↦ hinv_bd hs.1 ht⟩
    have hσ3 : σ < 3 := by linarith
    obtain ⟨C, hC, T₀, hT₀, hstrip⟩ := Lindelof.exists_uniform_strip_bound_of_boundary_orders
      hσ3 (by norm_num : (1 : ℝ) ≤ 2) hdiff hcont hgrow h1 h2
    have hexp_neg : ((3 - 2) * k + (2 - σ) * 0) / (3 - σ) < 0 := by
      rw [mul_zero, add_zero, show (3 - 2 : ℝ) * k = k by ring]
      exact div_neg_of_neg_of_pos hk (sub_pos.mpr hσ3)
    exact hnot_ge2 le_rfl hexp_neg (by
      rw [Lindelof.hasVerticalLineOrder_def]
      exact ⟨C, hC, T₀, (le_max_left 1 2).trans hT₀, fun t ht ↦ hstrip 2 ⟨hlt.le, by norm_num⟩ t ht⟩)

/-- Conditional on `RiemannHypothesis`, the reciprocal `s ↦ (riemannZeta s)⁻¹` has exact
Lindelöf exponent `0` on every vertical line `σ > 1 / 2`. -/
theorem lindelofMu_inv_riemannZeta_eq_zero_of_rh (hRH : _root_.RiemannHypothesis) {σ : ℝ}
    (hσ : 1 / 2 < σ) :
    Lindelof.lindelofMu (fun s ↦ (riemannZeta s)⁻¹) σ = 0 := by
  refine le_antisymm ?_ (Lindelof.lindelofMu_nonneg _ σ)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨C, hC, hbd⟩ := hRH.inv_zeta_bound_of_half_lt hσ hε
  exact (Lindelof.lindelofMu_le_of_hasVerticalLineOrder hε.le (by
    rw [Lindelof.hasVerticalLineOrder_def]
    exact ⟨C, hC, 2, by norm_num, fun t ht ↦ hbd le_rfl ht⟩)).trans_eq (by ring)

/-- Conditional on `RiemannHypothesis`, Hardy's `Z`-function satisfies `hardyZ = O(t ^ ε)` as
`t → +∞` for every `ε > 0`. -/
theorem hardyZ_isBigO_of_rh (hRH : _root_.RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    hardyZ =O[Filter.atTop] fun t : ℝ ↦ t ^ ε :=
  lindelofHypothesis_iff_hardyZ.mp hRH.lindelofHypothesis ε hε

/-- Conditional on `RiemannHypothesis`, the even `2k`-th moment `∫ t in 0..T, ‖ζ(1 / 2 + i t)‖^(2k)`
is `O(T ^ (1 + ε))` as `T → +∞`. -/
theorem integral_even_moment_isBigO_of_rh (hRH : _root_.RiemannHypothesis) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * Complex.I)‖ ^ (2 * k))
      =O[Filter.atTop] fun T : ℝ ↦ T ^ (1 + ε) :=
  hRH.lindelofHypothesis.integral_even_moment_isBigO k hε

/-- Conditional on `RiemannHypothesis`, the even `2k`-th moment `∫ t in 0..T, hardyZ t ^ (2k)`
is `O(T ^ (1 + ε))` as `T → +∞`. -/
theorem integral_hardyZ_pow_isBigO_of_rh (hRH : _root_.RiemannHypothesis) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, hardyZ t ^ (2 * k))
      =O[Filter.atTop] fun T : ℝ ↦ T ^ (1 + ε) :=
  hRH.lindelofHypothesis.integral_hardyZ_pow_isBigO k hε

/-- Conditional on `RiemannHypothesis`, `‖logDeriv riemannZeta s‖ ≤ C * (Real.log s.im) ^ α`
with `α ∈ (0, 1)` on every closed half-plane `σ₀ ≤ s.re` (`1 / 2 < σ₀`, `4 ≤ s.im`). -/
theorem exists_norm_logDeriv_riemannZeta_le_log_rpow_of_rh (hRH : _root_.RiemannHypothesis)
    {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C > 0, ∀ s : ℂ, σ₀ ≤ s.re → 4 ≤ s.im →
      ‖logDeriv riemannZeta s‖ ≤ C * (Real.log s.im) ^ α :=
  hRH.exists_norm_logDeriv_riemannZeta_le_log_rpow hσ₀

end MathPapers.LindelofHypothesis
