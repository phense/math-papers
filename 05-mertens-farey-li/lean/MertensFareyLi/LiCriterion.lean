module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSum
public import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Li's Criterion, the Keiper–Li Generating Function, and Zero-Transform Symmetries

This module formalizes Xian-Jin Li's (1997) positivity criterion for the Riemann Hypothesis and
Keiper's (1992) power-series generating function without importing
`PaperLib.NumberTheory.LSeries.RiemannHypothesis`:

* The Möbius zero-transform `liZeroTransform ρ = 1 - 1 / ρ`, its reflection/conjugation
  symmetries, and its norm identity `‖1 - 1/ρ‖² = 1 + (1 - 2 Re ρ)/‖ρ‖²`.
* Absolute summability of `liRealTerm n i = Re(1 - (1 - 1/ρ_i)^n)` over `i : Complex.ZetaZeroIdx`
  via the binomial expansion in `-1/ρ_i`, yielding `liCoeff n` (`λ_n`).
* Exact evaluations `liCoeff 0 = 0`,
  `liCoeff 1 = 1 + γ/2 - (1/2) log(4π) = Complex.ramanujanTau / 2 > 0`, and symmetric truncations
  `|Im ρ_i| ≤ T` and `‖ρ_i‖ ≤ R`.
* Paired-zero analytic continuation of the Keiper–Li generating function
  `liGeneratingFun z = (1 - z)⁻² (ξ'/ξ)((1 - z)⁻¹)` on a neighborhood of `z = 0`, proving
  `(liCoeff (n + 1) : ℂ) = iteratedDeriv n liGeneratingFun 0 / n!`.
* Forward strict positivity: assuming `RiemannHypothesis`, `0 < liCoeff n` for all `n ≥ 1`
  (using `Complex.tendsto_zetaZeroPosOrd_atTop` to find a high zero `t > 2n` with positive
  contribution).
* Bombieri–Lagarias / simultaneous box-pigeonhole converse: assuming `¬ RiemannHypothesis`,
  `liCoeff n` is unbounded below (`∀ B, ∃ n ≥ 1, liCoeff n < B`), yielding bidirectional
  equivalences `RiemannHypothesis ↔ ∀ n ≥ 1, 0 ≤ liCoeff n`,
  `RiemannHypothesis ↔ ∀ n ≥ 1, 0 < liCoeff n`, and
  `RiemannHypothesis ↔ BddBelow (Set.range fun n ↦ liCoeff n)`.
-/

open Filter MeasureTheory Real Set Topology
open scoped BigOperators ComplexConjugate

public section

namespace MathPapers.MertensFareyLi

/-! ### 1. Public Definitions and Zero-Transform Symmetries -/

/-- Möbius transform mapping a nontrivial zero `ρ` to `w = 1 - 1 / ρ` on the unit disk/circle. -/
@[expose] noncomputable def liZeroTransform (ρ : ℂ) : ℂ :=
  1 - 1 / ρ

/-- Complex Li summand `1 - (1 - 1 / ρ)^n`. -/
@[expose] noncomputable def liComplexTerm (n : ℕ) (ρ : ℂ) : ℂ :=
  1 - (liZeroTransform ρ) ^ n

/-- Real part of the `n`-th Li summand at the `i`-th nontrivial zero `ρ_i = zetaZeroVal i`. -/
@[expose] noncomputable def liRealTerm (n : ℕ) (i : Complex.ZetaZeroIdx) : ℝ :=
  (liComplexTerm n (Complex.zetaZeroVal i)).re

/-- The `n`-th Li coefficient `λ_n = ∑' i, Re(1 - (1 - 1 / ρ_i)^n)` over all nontrivial zeros of `ζ`
counted with multiplicity. -/
@[expose] noncomputable def liCoeff (n : ℕ) : ℝ :=
  ∑' i : Complex.ZetaZeroIdx, liRealTerm n i

/-- Keiper–Li generating function `(1 - z)⁻² (ξ'/ξ)((1 - z)⁻¹)`, analytic around `z = 0` with
Maclaurin coefficients `λ_{n+1}`. -/
@[expose] noncomputable def liGeneratingFun (z : ℂ) : ℂ :=
  (1 - z)⁻¹ ^ 2 * logDeriv TauCeti.LFunctions.zetaEntireCompletion ((1 - z)⁻¹)

lemma liZeroTransform_def (ρ : ℂ) : liZeroTransform ρ = 1 - 1 / ρ := rfl

lemma liZeroTransform_ne_zero {ρ : ℂ} (hρ1 : ρ ≠ 1) : liZeroTransform ρ ≠ 0 := by
  intro h
  rw [liZeroTransform, sub_eq_zero, one_div] at h
  have h1 : ρ * 1 = ρ * ρ⁻¹ := congrArg (ρ * ·) h
  rcases eq_or_ne ρ 0 with rfl | hρ0
  · simp at h
  · rw [mul_one, mul_inv_cancel₀ hρ0] at h1
    exact hρ1 h1

theorem liZeroTransform_one_sub {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    liZeroTransform (1 - ρ) = (liZeroTransform ρ)⁻¹ := by
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.symm
  rw [liZeroTransform, liZeroTransform]
  field_simp [hρ0, h1ρ]
  ring

theorem liZeroTransform_conj (ρ : ℂ) :
    liZeroTransform (conj ρ) = conj (liZeroTransform ρ) := by
  simp [liZeroTransform]

theorem norm_sq_liZeroTransform {ρ : ℂ} (hρ0 : ρ ≠ 0) :
    ‖liZeroTransform ρ‖ ^ 2 = 1 + (1 - 2 * ρ.re) / ‖ρ‖ ^ 2 := by
  have hρn : ‖ρ‖ ≠ 0 := norm_ne_zero_iff.mpr hρ0
  have hrew : liZeroTransform ρ = (ρ - 1) / ρ := by
    rw [liZeroTransform]; field_simp [hρ0]
  rw [hrew, norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  have hre : (ρ - 1).re = ρ.re - 1 := by simp
  have him : (ρ - 1).im = ρ.im := by simp
  rw [hre, him]
  have hnorm_sq : ρ.re * ρ.re + ρ.im * ρ.im = ‖ρ‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [hnorm_sq]
  field_simp [hρn]
  rw [← hnorm_sq]
  ring

theorem norm_liZeroTransform_eq_one_iff {ρ : ℂ} (hρ0 : ρ ≠ 0) :
    ‖liZeroTransform ρ‖ = 1 ↔ ρ.re = 1 / 2 := by
  have hρn : ‖ρ‖ ≠ 0 := norm_ne_zero_iff.mpr hρ0
  have hsq1 : ‖liZeroTransform ρ‖ = 1 ↔ ‖liZeroTransform ρ‖ ^ 2 = 1 :=
    ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith [norm_nonneg (liZeroTransform ρ)]⟩
  rw [hsq1, norm_sq_liZeroTransform hρ0]
  constructor
  · intro h
    have hdiv : (1 - 2 * ρ.re) / ‖ρ‖ ^ 2 = 0 := by linarith
    rcases div_eq_zero_iff.mp hdiv with hnum | hden
    · linarith
    · exact absurd (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp hden) hρn
  · intro hre
    rw [hre]
    norm_num

theorem one_lt_norm_liZeroTransform_iff {ρ : ℂ} (hρ0 : ρ ≠ 0) :
    1 < ‖liZeroTransform ρ‖ ↔ ρ.re < 1 / 2 := by
  have hnn : 0 ≤ ‖liZeroTransform ρ‖ := norm_nonneg _
  have hρpos : 0 < ‖ρ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hρ0)
  have hsq : 1 < ‖liZeroTransform ρ‖ ↔ 1 < ‖liZeroTransform ρ‖ ^ 2 := by
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [hsq, norm_sq_liZeroTransform hρ0, lt_add_iff_pos_right, div_pos_iff_of_pos_right hρpos]
  constructor <;> intro h <;> linarith

theorem riemannHypothesis_iff_forall_zetaZeroVal_re_eq_half :
    RiemannHypothesis ↔ ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).re = 1 / 2 := by
  refine ⟨fun hRH i ↦ Complex.zetaZeroVal_re_eq_half_of_rh hRH i, fun hall ↦ ?_⟩
  rw [riemannHypothesis_iff_strip]
  intro s hs0 hs1 hζ
  have hs_ne1 : s ≠ 1 := fun h1 ↦ by subst h1; norm_num at hs1
  have hξ0 : TauCeti.LFunctions.zetaEntireCompletion s = 0 :=
    (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hs0 hs_ne1).mpr hζ
  let ρ₀ : Complex.ZetaZeroSupport :=
    ⟨s, (Complex.divisor_zetaEntireCompletion_ne_zero_iff s).mpr hξ0⟩
  let i : Complex.ZetaZeroIdx := ⟨ρ₀, ⟨0, Complex.zetaZeroMult_pos ρ₀⟩⟩
  simpa [i, ρ₀, Complex.zetaZeroVal_def] using hall i

/-! ### 2. Binomial Bounds, Absolute Summability, and `λ₀, λ₁` -/

private lemma choose_le_sq_mul_choose_sub_two {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    Nat.choose n k ≤ n ^ 2 * Nat.choose (n - 2) (k - 2) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := hk2.trans hkn
  have hk1 : 1 ≤ k := by omega
  have hstep1 : Nat.choose n k ≤ n * Nat.choose (n - 1) (k - 1) := by
    have heq := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    rw [Nat.sub_add_cancel hn1, Nat.sub_add_cancel hk1] at heq
    have hmul : Nat.choose n k ≤ Nat.choose n k * k := Nat.le_mul_of_pos_right _ hk1
    rw [← heq] at hmul
    exact hmul
  have hstep2 : Nat.choose (n - 1) (k - 1) ≤ (n - 1) * Nat.choose (n - 2) (k - 2) := by
    have hk1' : 1 ≤ k - 1 := by omega
    have hn1' : 1 ≤ n - 1 := by omega
    have heq := Nat.add_one_mul_choose_eq (n - 2) (k - 2)
    rw [show n - 2 + 1 = n - 1 by omega, show k - 2 + 1 = k - 1 by omega] at heq
    have hmul : Nat.choose (n - 1) (k - 1) ≤ Nat.choose (n - 1) (k - 1) * (k - 1) :=
      Nat.le_mul_of_pos_right _ hk1'
    rw [← heq] at hmul
    exact hmul
  calc Nat.choose n k ≤ n * Nat.choose (n - 1) (k - 1) := hstep1
    _ ≤ n * ((n - 1) * Nat.choose (n - 2) (k - 2)) := Nat.mul_le_mul_left n hstep2
    _ ≤ n * (n * Nat.choose (n - 2) (k - 2)) :=
        Nat.mul_le_mul_left n (Nat.mul_le_mul_right _ (Nat.sub_le n 1))
    _ = n ^ 2 * Nat.choose (n - 2) (k - 2) := by ring

private lemma abs_liRealTerm_binomial_bound {n : ℕ} {ρ : ℂ} (hn : 1 ≤ n)
    (hρ0 : ρ ≠ 0) (hρ_re0 : 0 < ρ.re) (hρ_re1 : ρ.re < 1) :
    |(liComplexTerm n ρ).re| ≤
      ((n : ℝ) + (n : ℝ) ^ 2 * (1 + 1 / ‖ρ‖) ^ (n - 2)) / ‖ρ‖ ^ 2 := by
  have hρn : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ0
  have hre_part : |((n : ℂ) / ρ).re| ≤ (n : ℝ) / ‖ρ‖ ^ 2 := by
    have hdiv : ((n : ℂ) / ρ).re = (n : ℝ) * ρ.re / ‖ρ‖ ^ 2 := by
      rw [div_eq_mul_inv, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
        sub_zero, Complex.inv_re, Complex.normSq_eq_norm_sq]
      ring
    rw [hdiv, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * ρ.re / ‖ρ‖ ^ 2)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) hρ_re1.le)
      (sq_nonneg _)
  rcases eq_or_ne n 1 with rfl | hn1
  · have h1 : liComplexTerm 1 ρ = (1 : ℂ) / ρ := by
      rw [liComplexTerm, pow_one, liZeroTransform]; ring
    rw [h1]
    have hbd : |((1 : ℂ) / ρ).re| ≤ (1 : ℝ) / ‖ρ‖ ^ 2 := by simpa using hre_part
    have hextra : (1 : ℝ) ≤ ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) ^ 2 * (1 + 1 / ‖ρ‖) ^ (1 - 2 : ℕ) := by
      simp only [Nat.cast_one, one_pow, one_mul]
      exact le_add_of_nonneg_right (by positivity)
    exact hbd.trans (div_le_div_of_nonneg_right hextra (sq_nonneg _))
  · have hn2 : 2 ≤ n := by omega
    let x : ℂ := -(1 / ρ)
    have hx_norm : ‖x‖ = 1 / ‖ρ‖ := by simp [x]
    have hbin : (1 + x) ^ n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * x ^ k := by
      rw [add_comm (1 : ℂ) x, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, mul_comm]
    have hw_eq : liZeroTransform ρ = 1 + x := by simp [liZeroTransform, x, sub_eq_add_neg]
    have hsum_split : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * x ^ k =
        1 + (n : ℂ) * x + ∑ k ∈ Finset.Icc 2 n, (n.choose k : ℂ) * x ^ k := by
      have h0 : Finset.range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h0, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.choose_one_right,
        pow_one, add_assoc]
    have hdiff_eq : liComplexTerm n ρ =
        (n : ℂ) / ρ - ∑ k ∈ Finset.Icc 2 n, (n.choose k : ℂ) * x ^ k := by
      rw [liComplexTerm, hw_eq, hbin, hsum_split]
      have hnx : -(n : ℂ) * x = (n : ℂ) / ρ := by simp [x]; ring
      linear_combination -hnx
    have htail_norm : ‖∑ k ∈ Finset.Icc 2 n, (n.choose k : ℂ) * x ^ k‖ ≤
        ((n : ℝ) ^ 2 * (1 + 1 / ‖ρ‖) ^ (n - 2)) / ‖ρ‖ ^ 2 := by
      have hterm : ∀ k ∈ Finset.Icc 2 n, ‖(n.choose k : ℂ) * x ^ k‖ ≤
          ((n : ℝ) ^ 2 / ‖ρ‖ ^ 2) *
            ((Nat.choose (n - 2) (k - 2) : ℝ) * (1 / ‖ρ‖) ^ (k - 2)) := fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk
        have hch : (Nat.choose n k : ℝ) ≤ (n : ℝ) ^ 2 * (Nat.choose (n - 2) (k - 2) : ℝ) := by
          exact_mod_cast choose_le_sq_mul_choose_sub_two hk.1 hk.2
        have hpow_k : k = 2 + (k - 2) := (Nat.add_sub_cancel' hk.1).symm
        rw [norm_mul, Complex.norm_natCast, norm_pow, hx_norm]
        calc (Nat.choose n k : ℝ) * (1 / ‖ρ‖) ^ k
            ≤ ((n : ℝ) ^ 2 * (Nat.choose (n - 2) (k - 2) : ℝ)) *
                ((1 / ‖ρ‖) ^ 2 * (1 / ‖ρ‖) ^ (k - 2)) := by
              rw [← pow_add, ← hpow_k]
              exact mul_le_mul_of_nonneg_right hch (by positivity)
          _ = ((n : ℝ) ^ 2 / ‖ρ‖ ^ 2) *
                ((Nat.choose (n - 2) (k - 2) : ℝ) * (1 / ‖ρ‖) ^ (k - 2)) := by
              rw [one_div, inv_pow]; ring
      have hsum_shift : ∑ k ∈ Finset.Icc 2 n,
            ((Nat.choose (n - 2) (k - 2) : ℝ) * (1 / ‖ρ‖) ^ (k - 2)) =
          (1 + 1 / ‖ρ‖) ^ (n - 2) := by
        have hbij : ∑ k ∈ Finset.Icc 2 n,
              ((Nat.choose (n - 2) (k - 2) : ℝ) * (1 / ‖ρ‖) ^ (k - 2)) =
            ∑ j ∈ Finset.range (n - 1),
              ((Nat.choose (n - 2) j : ℝ) * (1 / ‖ρ‖) ^ j) := by
          refine Finset.sum_nbij (fun k ↦ k - 2)
            (fun k hk ↦ Finset.mem_range.mpr (by
              simp only [Finset.mem_Icc] at hk; omega))
            (fun a ha b hb hab ↦ by
              dsimp only at hab
              simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega)
            (fun j hj ↦ ⟨j + 2, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by
              simp only [Finset.mem_coe, Finset.mem_range] at hj; omega)), by
              dsimp only; omega⟩)
            fun k _ ↦ rfl
        rw [hbij, show n - 1 = (n - 2) + 1 by omega, add_comm (1 : ℝ) (1 / ‖ρ‖), add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [one_pow, mul_one, mul_comm]
      calc ‖∑ k ∈ Finset.Icc 2 n, (n.choose k : ℂ) * x ^ k‖
          ≤ ∑ k ∈ Finset.Icc 2 n, ‖(n.choose k : ℂ) * x ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 2 n, ((n : ℝ) ^ 2 / ‖ρ‖ ^ 2) *
              ((Nat.choose (n - 2) (k - 2) : ℝ) * (1 / ‖ρ‖) ^ (k - 2)) :=
            Finset.sum_le_sum hterm
        _ = ((n : ℝ) ^ 2 / ‖ρ‖ ^ 2) *
              ∑ k ∈ Finset.Icc 2 n,
                ((Nat.choose (n - 2) (k - 2) : ℝ) * (1 / ‖ρ‖) ^ (k - 2)) :=
            (Finset.mul_sum _ _ _).symm
        _ = ((n : ℝ) ^ 2 / ‖ρ‖ ^ 2) * (1 + 1 / ‖ρ‖) ^ (n - 2) := by rw [hsum_shift]
        _ = ((n : ℝ) ^ 2 * (1 + 1 / ‖ρ‖) ^ (n - 2)) / ‖ρ‖ ^ 2 := by ring
    have htail_re : |(∑ k ∈ Finset.Icc 2 n, (n.choose k : ℂ) * x ^ k).re| ≤
        ((n : ℝ) ^ 2 * (1 + 1 / ‖ρ‖) ^ (n - 2)) / ‖ρ‖ ^ 2 :=
      (Complex.abs_re_le_norm _).trans htail_norm
    rw [hdiff_eq, Complex.sub_re]
    calc |((n : ℂ) / ρ).re - (∑ k ∈ Finset.Icc 2 n, (n.choose k : ℂ) * x ^ k).re|
        ≤ |((n : ℂ) / ρ).re| +
            |(∑ k ∈ Finset.Icc 2 n, (n.choose k : ℂ) * x ^ k).re| := abs_sub _ _
      _ ≤ (n : ℝ) / ‖ρ‖ ^ 2 +
            ((n : ℝ) ^ 2 * (1 + 1 / ‖ρ‖) ^ (n - 2)) / ‖ρ‖ ^ 2 := add_le_add hre_part htail_re
      _ = ((n : ℝ) + (n : ℝ) ^ 2 * (1 + 1 / ‖ρ‖) ^ (n - 2)) / ‖ρ‖ ^ 2 := by ring

private lemma exists_pos_le_norm_zetaZeroVal :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ i : Complex.ZetaZeroIdx, c₀ ≤ ‖Complex.zetaZeroVal i‖ := by
  have hfin : {i : Complex.ZetaZeroIdx | ‖Complex.zetaZeroVal i‖ ≤ 1}.Finite :=
    Complex.finite_zetaZeroIdx_norm_le 1
  rcases Set.eq_empty_or_nonempty {i : Complex.ZetaZeroIdx | ‖Complex.zetaZeroVal i‖ ≤ 1} with
    hempty | hne
  · refine ⟨1, one_pos, fun i ↦ ?_⟩
    by_contra hlt
    have hi : i ∈ {i : Complex.ZetaZeroIdx | ‖Complex.zetaZeroVal i‖ ≤ 1} := by
      change ‖Complex.zetaZeroVal i‖ ≤ 1
      linarith
    rw [hempty] at hi
    exact hi
  · let F := hfin.toFinset
    have hFne : F.Nonempty := by
      rcases hne with ⟨i₀, hi₀⟩
      exact ⟨i₀, hfin.mem_toFinset.mpr hi₀⟩
    obtain ⟨i_min, _, hi_min⟩ := F.exists_min_image (fun i ↦ ‖Complex.zetaZeroVal i‖) hFne
    have hc_pos : 0 < min 1 ‖Complex.zetaZeroVal i_min‖ :=
      lt_min one_pos (norm_pos_iff.mpr (Complex.zetaZeroVal_ne_zero i_min))
    refine ⟨min 1 ‖Complex.zetaZeroVal i_min‖, hc_pos, fun i ↦ ?_⟩
    by_cases hi1 : ‖Complex.zetaZeroVal i‖ ≤ 1
    · exact (min_le_right _ _).trans (hi_min i (hfin.mem_toFinset.mpr hi1))
    · exact (min_le_left _ _).trans (by linarith)

theorem abs_liRealTerm_le (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : Complex.ZetaZeroIdx,
      |liRealTerm n i| ≤ C * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := by
  obtain ⟨c₀, hc₀, hnorm⟩ := exists_pos_le_norm_zetaZeroVal
  cases n with
  | zero =>
    refine ⟨1, one_pos, fun i ↦ ?_⟩
    simp [liRealTerm, liComplexTerm]
  | succ m =>
    let C : ℝ := (m + 1 : ℝ) + (m + 1 : ℝ) ^ 2 * (1 + 1 / c₀) ^ ((m + 1) - 2)
    have hC : 0 < C := by positivity
    refine ⟨C, hC, fun i ↦ ?_⟩
    have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
    have hbd := abs_liRealTerm_binomial_bound (show 1 ≤ m + 1 by omega)
      (Complex.zetaZeroVal_ne_zero i) hstrip.1 hstrip.2.1
    simp only [Nat.cast_add, Nat.cast_one] at hbd
    change |liRealTerm (m + 1) i| ≤
      ((m + 1 : ℝ) + (m + 1 : ℝ) ^ 2 * (1 + 1 / ‖Complex.zetaZeroVal i‖) ^ ((m + 1) - 2)) /
        ‖Complex.zetaZeroVal i‖ ^ 2 at hbd
    have hpow : (1 + 1 / ‖Complex.zetaZeroVal i‖) ^ ((m + 1) - 2) ≤
        (1 + 1 / c₀) ^ ((m + 1) - 2) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      gcongr
      exact hnorm i
    calc |liRealTerm (m + 1) i|
        ≤ ((m + 1 : ℝ) + (m + 1 : ℝ) ^ 2 * (1 + 1 / ‖Complex.zetaZeroVal i‖) ^ ((m + 1) - 2)) /
            ‖Complex.zetaZeroVal i‖ ^ 2 := hbd
      _ ≤ C / ‖Complex.zetaZeroVal i‖ ^ 2 := by
          dsimp [C]
          gcongr
      _ = C * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := div_eq_mul_inv _ _

theorem summable_liRealTerm (n : ℕ) : Summable (liRealTerm n) := by
  obtain ⟨C, hC, hbd⟩ := abs_liRealTerm_le n
  have hdom : Summable (fun i : Complex.ZetaZeroIdx ↦ C * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹) :=
    Complex.summable_zetaZeroVal_inv_norm_sq.mul_left C
  exact hdom.of_norm_bounded fun i ↦ by
    simpa [Real.norm_eq_abs] using hbd i

theorem liCoeff_zero : liCoeff 0 = 0 := by
  simp [liCoeff, liRealTerm, liComplexTerm]

theorem liCoeff_one_eq :
    liCoeff 1 = 1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 := by
  have hterm : ∀ i : Complex.ZetaZeroIdx, liRealTerm 1 i = ((Complex.zetaZeroVal i)⁻¹).re :=
    fun i ↦ by simp [liRealTerm, liComplexTerm, liZeroTransform]
  simp_rw [liCoeff, hterm]
  exact Complex.tsum_re_inv_zetaZeroVal

theorem liCoeff_one_eq_half_ramanujanTau :
    liCoeff 1 = Complex.ramanujanTau / 2 := by
  rw [liCoeff_one_eq, Complex.ramanujanTau_def]
  ring

theorem liCoeff_one_pos : 0 < liCoeff 1 := by
  rw [liCoeff_one_eq_half_ramanujanTau]
  exact div_pos Complex.ramanujanTau_pos two_pos

theorem liCoeff_one_gt_bound : (45 : ℝ) / 2000 < liCoeff 1 := by
  rw [liCoeff_one_eq_half_ramanujanTau]
  linarith [Complex.ramanujanTau_gt]

theorem liCoeff_one_lt_bound : liCoeff 1 < (47 : ℝ) / 2000 := by
  rw [liCoeff_one_eq_half_ramanujanTau]
  linarith [Complex.ramanujanTau_lt]

theorem liRealTerm_one_sub {n : ℕ} (i : Complex.ZetaZeroIdx) :
    liRealTerm n (Complex.zetaZeroOneSub i) =
      (1 - (liZeroTransform (Complex.zetaZeroVal i))⁻¹ ^ n).re := by
  have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
  have hρ0 : Complex.zetaZeroVal i ≠ 0 := Complex.zetaZeroVal_ne_zero i
  have hρ1 : Complex.zetaZeroVal i ≠ 1 := fun h ↦ by
    have : (Complex.zetaZeroVal i).re = 1 := by rw [h]; simp
    linarith [hstrip.2.1]
  simp [liRealTerm, liComplexTerm, Complex.zetaZeroVal_zetaZeroOneSub,
    liZeroTransform_one_sub hρ0 hρ1]

theorem liRealTerm_conj (n : ℕ) (i : Complex.ZetaZeroIdx) :
    liRealTerm n (Complex.zetaZeroConj i) = liRealTerm n i := by
  rw [liRealTerm, liComplexTerm, Complex.zetaZeroVal_zetaZeroConj, liZeroTransform_conj]
  have hc : (1 - (conj (liZeroTransform (Complex.zetaZeroVal i))) ^ n).re =
      (conj (1 - (liZeroTransform (Complex.zetaZeroVal i)) ^ n)).re := by
    simp
  rw [hc, Complex.conj_re]
  rfl

theorem tendsto_sum_liRealTerm_im_le (n : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ S : Finset Complex.ZetaZeroIdx,
      (∀ i : Complex.ZetaZeroIdx, |(Complex.zetaZeroVal i).im| ≤ T → i ∈ S) →
      |∑ i ∈ S, liRealTerm n i - liCoeff n| < ε := by
  intro ε hε
  obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp (summable_liRealTerm n).hasSum ε hε
  rcases S₀.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, fun S _ ↦ ?_⟩
    change dist (∑ i ∈ S, liRealTerm n i) (∑' i : Complex.ZetaZeroIdx, liRealTerm n i) < ε
    exact hS₀ S (Finset.empty_subset S)
  · obtain ⟨i₀, _, hi₀⟩ := S₀.exists_max_image (fun i ↦ |(Complex.zetaZeroVal i).im|) hne
    refine ⟨|(Complex.zetaZeroVal i₀).im|, fun S hS ↦ ?_⟩
    have hsub : S₀ ⊆ S := fun i hi ↦ hS i (hi₀ i hi)
    change dist (∑ i ∈ S, liRealTerm n i) (∑' i : Complex.ZetaZeroIdx, liRealTerm n i) < ε
    exact hS₀ S hsub

theorem tendsto_sum_liRealTerm_norm_le (n : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ S : Finset Complex.ZetaZeroIdx,
      (∀ i : Complex.ZetaZeroIdx, ‖Complex.zetaZeroVal i‖ ≤ R → i ∈ S) →
      |∑ i ∈ S, liRealTerm n i - liCoeff n| < ε := by
  intro ε hε
  obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp (summable_liRealTerm n).hasSum ε hε
  rcases S₀.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, fun S _ ↦ ?_⟩
    change dist (∑ i ∈ S, liRealTerm n i) (∑' i : Complex.ZetaZeroIdx, liRealTerm n i) < ε
    exact hS₀ S (Finset.empty_subset S)
  · obtain ⟨i₀, _, hi₀⟩ := S₀.exists_max_image (fun i ↦ ‖Complex.zetaZeroVal i‖) hne
    refine ⟨‖Complex.zetaZeroVal i₀‖, fun S hS ↦ ?_⟩
    have hsub : S₀ ⊆ S := fun i hi ↦ hS i (hi₀ i hi)
    change dist (∑ i ∈ S, liRealTerm n i) (∑' i : Complex.ZetaZeroIdx, liRealTerm n i) < ε
    exact hS₀ S hsub

/-! ### 3. Keiper–Li Generating Function and Iterated Derivatives -/

private lemma exists_norm_liZeroTransform_le :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ i : Complex.ZetaZeroIdx, ‖liZeroTransform (Complex.zetaZeroVal i)‖ ≤ R := by
  have hfin : {i : Complex.ZetaZeroIdx | ‖Complex.zetaZeroVal i‖ ≤ 1}.Finite :=
    Complex.finite_zetaZeroIdx_norm_le 1
  let F := hfin.toFinset
  rcases F.eq_empty_or_nonempty with hF | hF
  · refine ⟨2, le_rfl, fun i ↦ ?_⟩
    have hgt : 1 < ‖Complex.zetaZeroVal i‖ := by
      by_contra hle
      have hi : i ∈ F := hfin.mem_toFinset.mpr (by change ‖Complex.zetaZeroVal i‖ ≤ 1; linarith)
      rw [hF] at hi; exact Finset.notMem_empty i hi
    calc ‖liZeroTransform (Complex.zetaZeroVal i)‖
        = ‖(1 : ℂ) - 1 / Complex.zetaZeroVal i‖ := rfl
      _ ≤ ‖(1 : ℂ)‖ + ‖1 / Complex.zetaZeroVal i‖ := norm_sub_le _ _
      _ = 1 + 1 / ‖Complex.zetaZeroVal i‖ := by simp
      _ ≤ 1 + 1 := by gcongr; exact (div_le_one (by positivity)).mpr hgt.le
      _ = 2 := by ring
  · obtain ⟨i₀, _, hi₀⟩ := F.exists_max_image (fun i ↦ ‖liZeroTransform (Complex.zetaZeroVal i)‖) hF
    refine ⟨max 2 ‖liZeroTransform (Complex.zetaZeroVal i₀)‖, le_max_left _ _, fun i ↦ ?_⟩
    by_cases hi : ‖Complex.zetaZeroVal i‖ ≤ 1
    · exact (hi₀ i (hfin.mem_toFinset.mpr hi)).trans (le_max_right _ _)
    · have hgt : 1 < ‖Complex.zetaZeroVal i‖ := by linarith
      calc ‖liZeroTransform (Complex.zetaZeroVal i)‖
          ≤ 1 + 1 / ‖Complex.zetaZeroVal i‖ := by
            calc ‖(1 : ℂ) - 1 / Complex.zetaZeroVal i‖
                ≤ ‖(1 : ℂ)‖ + ‖1 / Complex.zetaZeroVal i‖ := norm_sub_le _ _
              _ = 1 + 1 / ‖Complex.zetaZeroVal i‖ := by simp
        _ ≤ 2 := by
            have : 1 / ‖Complex.zetaZeroVal i‖ ≤ 1 := (div_le_one (by positivity)).mpr hgt.le
            linarith
        _ ≤ max 2 _ := le_max_left _ _

private lemma exists_inv_mul_one_sub_norm_le :
    ∃ K : ℝ, 0 < K ∧ ∀ i : Complex.ZetaZeroIdx,
      ‖Complex.zetaZeroVal i * (1 - Complex.zetaZeroVal i)‖⁻¹ ≤ K * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := by
  have hfin : {i : Complex.ZetaZeroIdx | ‖Complex.zetaZeroVal i‖ ≤ 2}.Finite :=
    Complex.finite_zetaZeroIdx_norm_le 2
  let F := hfin.toFinset
  let ratio : Complex.ZetaZeroIdx → ℝ := fun i ↦ ‖Complex.zetaZeroVal i‖ / ‖1 - Complex.zetaZeroVal i‖
  have hone_sub_ne : ∀ i : Complex.ZetaZeroIdx, 1 - Complex.zetaZeroVal i ≠ 0 := fun i h ↦ by
    have heq : (Complex.zetaZeroVal i).re = 1 := by
      have : Complex.zetaZeroVal i = 1 := sub_eq_zero.mp h |>.symm
      rw [this]; simp
    linarith [(Complex.zetaZeroVal_mem_criticalStrip i).2.1]
  have hlarge : ∀ i : Complex.ZetaZeroIdx, 2 ≤ ‖Complex.zetaZeroVal i‖ →
      ‖Complex.zetaZeroVal i * (1 - Complex.zetaZeroVal i)‖⁻¹ ≤ 2 * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := by
    intro i hi2
    have hρ_pos : 0 < ‖Complex.zetaZeroVal i‖ :=
      norm_pos_iff.mpr (Complex.zetaZeroVal_ne_zero i)
    have hsub : ‖Complex.zetaZeroVal i‖ / 2 ≤ ‖1 - Complex.zetaZeroVal i‖ := by
      have h1 : ‖Complex.zetaZeroVal i‖ - 1 ≤ ‖Complex.zetaZeroVal i - 1‖ := by
        have h := norm_sub_norm_le (Complex.zetaZeroVal i) (1 : ℂ)
        simpa only [norm_one] using h
      rw [norm_sub_rev]
      linarith
    have hmul : ‖Complex.zetaZeroVal i‖ ^ 2 / 2 ≤
        ‖Complex.zetaZeroVal i‖ * ‖1 - Complex.zetaZeroVal i‖ := by
      nlinarith
    rw [norm_mul, inv_eq_one_div, inv_eq_one_div]
    calc 1 / (‖Complex.zetaZeroVal i‖ * ‖1 - Complex.zetaZeroVal i‖)
        ≤ 1 / (‖Complex.zetaZeroVal i‖ ^ 2 / 2) :=
          one_div_le_one_div_of_le (by positivity) hmul
      _ = 2 * (1 / ‖Complex.zetaZeroVal i‖ ^ 2) := by ring
  rcases F.eq_empty_or_nonempty with hF | hF
  · refine ⟨2, two_pos, fun i ↦ hlarge i ?_⟩
    by_contra hlt
    have hi : i ∈ F := hfin.mem_toFinset.mpr (by change ‖Complex.zetaZeroVal i‖ ≤ 2; linarith)
    rw [hF] at hi; exact Finset.notMem_empty i hi
  · obtain ⟨i₀, _, hi₀⟩ := F.exists_max_image ratio hF
    let K : ℝ := max 2 (ratio i₀)
    have hK : 0 < K := lt_of_lt_of_le two_pos (le_max_left _ _)
    refine ⟨K, hK, fun i ↦ ?_⟩
    by_cases hi2 : ‖Complex.zetaZeroVal i‖ ≤ 2
    · have hle : ratio i ≤ K := (hi₀ i (hfin.mem_toFinset.mpr hi2)).trans (le_max_right _ _)
      have hρ_pos : 0 < ‖Complex.zetaZeroVal i‖ :=
        norm_pos_iff.mpr (Complex.zetaZeroVal_ne_zero i)
      have hsub_pos : 0 < ‖1 - Complex.zetaZeroVal i‖ := norm_pos_iff.mpr (hone_sub_ne i)
      rw [norm_mul]
      calc (‖Complex.zetaZeroVal i‖ * ‖1 - Complex.zetaZeroVal i‖)⁻¹
          = ratio i * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := by
            dsimp [ratio]
            field_simp [hρ_pos.ne', hsub_pos.ne']
        _ ≤ K * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (sq_nonneg _))
    · have hi2' : 2 ≤ ‖Complex.zetaZeroVal i‖ := by linarith
      exact (hlarge i hi2').trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (sq_nonneg _)))

private lemma pair_geom_identity {ρ : ℂ} (k : ℕ) (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    (1 - ρ) * (liZeroTransform ρ) ^ k + ρ * (liZeroTransform (1 - ρ)) ^ k =
      1 + ∑ j ∈ Finset.Icc 1 k, ((liZeroTransform ρ) ^ j + (liZeroTransform (1 - ρ)) ^ j) := by
  let w : ℂ := liZeroTransform ρ
  let w' : ℂ := liZeroTransform (1 - ρ)
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.symm
  have hw_sub : (1 - ρ) * (w - 1) = w := by
    dsimp [w, liZeroTransform]; field_simp [hρ0]; ring
  have hw'_sub : ρ * (w' - 1) = w' := by
    dsimp [w', liZeroTransform]; field_simp [h1ρ]; ring
  induction k with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hstep : (1 - ρ) * w ^ (m + 1) + ρ * w' ^ (m + 1) =
        ((1 - ρ) * w ^ m + ρ * w' ^ m) + (w ^ (m + 1) + w' ^ (m + 1)) := by
      calc (1 - ρ) * w ^ (m + 1) + ρ * w' ^ (m + 1)
          = (1 - ρ) * w ^ m * w + ρ * w' ^ m * w' := by ring
        _ = (1 - ρ) * w ^ m + (1 - ρ) * (w - 1) * w ^ m +
            (ρ * w' ^ m + ρ * (w' - 1) * w' ^ m) := by ring
        _ = (1 - ρ) * w ^ m + w * w ^ m + (ρ * w' ^ m + w' * w' ^ m) := by
            rw [hw_sub, hw'_sub]
        _ = ((1 - ρ) * w ^ m + ρ * w' ^ m) + (w ^ (m + 1) + w' ^ (m + 1)) := by ring
    change (1 - ρ) * w ^ (m + 1) + ρ * w' ^ (m + 1) =
      1 + ∑ j ∈ Finset.Icc 1 (m + 1), (w ^ j + w' ^ j)
    rw [hstep, ih, hIcc, Finset.sum_insert (by simp)]
    ring

private lemma sum_range_pow_le_two_mul {R : ℝ} (hR : 2 ≤ R) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), R ^ j ≤ 2 * R ^ k := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hpow : 0 ≤ R ^ m := pow_nonneg (by linarith) m
    calc (∑ j ∈ Finset.range (m + 1), R ^ j) + R ^ (m + 1)
        ≤ 2 * R ^ m + R ^ (m + 1) := by gcongr
      _ ≤ R * R ^ m + R ^ (m + 1) := by gcongr
      _ = 2 * R ^ (m + 1) := by rw [pow_succ]; ring

private noncomputable def pairLiTerm (n : ℕ) (i : Complex.ZetaZeroIdx) : ℂ :=
  (1 / 2 : ℂ) * (liComplexTerm (n + 1) (Complex.zetaZeroVal i) +
    liComplexTerm (n + 1) (1 - Complex.zetaZeroVal i))

private lemma pairLiTerm_norm_le (R : ℝ) (hR : 2 ≤ R)
    (hR_bd : ∀ i : Complex.ZetaZeroIdx, ‖liZeroTransform (Complex.zetaZeroVal i)‖ ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ i : Complex.ZetaZeroIdx,
      ‖pairLiTerm n i‖ ≤ C * R ^ n * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := by
  obtain ⟨K, hK, hK_bd⟩ := exists_inv_mul_one_sub_norm_le
  refine ⟨4 * K, by positivity, fun n i ↦ ?_⟩
  let ρ : ℂ := Complex.zetaZeroVal i
  have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
  have hρ0 : ρ ≠ 0 := Complex.zetaZeroVal_ne_zero i
  have hρ1 : ρ ≠ 1 := fun h ↦ by
    have : ρ.re = 1 := by rw [h]; simp
    linarith [hstrip.2.1]
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.symm
  let w : ℂ := liZeroTransform ρ
  let w' : ℂ := liZeroTransform (1 - ρ)
  have hw_bd : ‖w‖ ≤ R := hR_bd i
  have hw'_bd : ‖w'‖ ≤ R := by
    change ‖liZeroTransform (1 - Complex.zetaZeroVal i)‖ ≤ R
    rw [← Complex.zetaZeroVal_zetaZeroOneSub i]
    exact hR_bd (Complex.zetaZeroOneSub i)
  have hgeom1 : 1 - w ^ (n + 1) = (1 - w) * ∑ k ∈ Finset.range (n + 1), w ^ k := by
    symm
    calc (1 - w) * ∑ k ∈ Finset.range (n + 1), w ^ k
        = -((∑ k ∈ Finset.range (n + 1), w ^ k) * (w - 1)) := by ring
      _ = -(w ^ (n + 1) - 1) := by rw [geom_sum_mul]
      _ = 1 - w ^ (n + 1) := by ring
  have hgeom2 : 1 - w' ^ (n + 1) = (1 - w') * ∑ k ∈ Finset.range (n + 1), w' ^ k := by
    symm
    calc (1 - w') * ∑ k ∈ Finset.range (n + 1), w' ^ k
        = -((∑ k ∈ Finset.range (n + 1), w' ^ k) * (w' - 1)) := by ring
      _ = -(w' ^ (n + 1) - 1) := by rw [geom_sum_mul]
      _ = 1 - w' ^ (n + 1) := by ring
  have h1w : ρ * (1 - w) = 1 := by dsimp [w, liZeroTransform]; field_simp [hρ0]; ring
  have h1w' : (1 - ρ) * (1 - w') = 1 := by dsimp [w', liZeroTransform]; field_simp [h1ρ]; ring
  have hid : 2 * ρ * (1 - ρ) * pairLiTerm n i =
      ∑ k ∈ Finset.range (n + 1), ((1 - ρ) * w ^ k + ρ * w' ^ k) := by
    dsimp [pairLiTerm, liComplexTerm]
    change 2 * ρ * (1 - ρ) * ((1 / 2 : ℂ) * ((1 - w ^ (n + 1)) + (1 - w' ^ (n + 1)))) = _
    rw [hgeom1, hgeom2]
    calc 2 * ρ * (1 - ρ) * ((1 / 2 : ℂ) * ((1 - w) * ∑ k ∈ Finset.range (n + 1), w ^ k +
            (1 - w') * ∑ k ∈ Finset.range (n + 1), w' ^ k))
        = (1 - ρ) * ((ρ * (1 - w)) * ∑ k ∈ Finset.range (n + 1), w ^ k) +
            ρ * (((1 - ρ) * (1 - w')) * ∑ k ∈ Finset.range (n + 1), w' ^ k) := by ring
      _ = (1 - ρ) * ∑ k ∈ Finset.range (n + 1), w ^ k +
            ρ * ∑ k ∈ Finset.range (n + 1), w' ^ k := by rw [h1w, h1w', one_mul, one_mul]
      _ = ∑ k ∈ Finset.range (n + 1), ((1 - ρ) * w ^ k + ρ * w' ^ k) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hterm_bd : ∀ k : ℕ, ‖(1 - ρ) * w ^ k + ρ * w' ^ k‖ ≤ 4 * R ^ k := fun k ↦ by
    rw [pair_geom_identity k hρ0 hρ1]
    have hsum_j : ‖1 + ∑ j ∈ Finset.Icc 1 k, (w ^ j + w' ^ j)‖ ≤
        1 + ∑ j ∈ Finset.Icc 1 k, 2 * R ^ j := by
      calc ‖(1 : ℂ) + ∑ j ∈ Finset.Icc 1 k, (w ^ j + w' ^ j)‖
          ≤ ‖(1 : ℂ)‖ + ‖∑ j ∈ Finset.Icc 1 k, (w ^ j + w' ^ j)‖ := norm_add_le _ _
        _ ≤ 1 + ∑ j ∈ Finset.Icc 1 k, ‖w ^ j + w' ^ j‖ := by
            gcongr; simp only [norm_one]; exact le_rfl; exact norm_sum_le _ _
        _ ≤ 1 + ∑ j ∈ Finset.Icc 1 k, (‖w‖ ^ j + ‖w'‖ ^ j) := by
            gcongr with j _
            calc ‖w ^ j + w' ^ j‖ ≤ ‖w ^ j‖ + ‖w' ^ j‖ := norm_add_le _ _
              _ = ‖w‖ ^ j + ‖w'‖ ^ j := by rw [norm_pow, norm_pow]
        _ ≤ 1 + ∑ j ∈ Finset.Icc 1 k, 2 * R ^ j := by
            gcongr with j _
            calc ‖w‖ ^ j + ‖w'‖ ^ j ≤ R ^ j + R ^ j :=
                  add_le_add (pow_le_pow_left₀ (norm_nonneg _) hw_bd j)
                    (pow_le_pow_left₀ (norm_nonneg _) hw'_bd j)
              _ = 2 * R ^ j := by ring
    have hrange_j : 1 + ∑ j ∈ Finset.Icc 1 k, 2 * R ^ j ≤
        2 * ∑ j ∈ Finset.range (k + 1), R ^ j := by
      have hins : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hins, Finset.sum_insert (by simp), pow_zero, mul_add, ← Finset.mul_sum]
      linarith
    exact hsum_j.trans (hrange_j.trans (by nlinarith [sum_range_pow_le_two_mul hR k]))
  have hprod_bd : ‖2 * ρ * (1 - ρ) * pairLiTerm n i‖ ≤ 8 * R ^ n := by
    rw [hid]
    calc ‖∑ k ∈ Finset.range (n + 1), ((1 - ρ) * w ^ k + ρ * w' ^ k)‖
        ≤ ∑ k ∈ Finset.range (n + 1), ‖(1 - ρ) * w ^ k + ρ * w' ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), 4 * R ^ k := Finset.sum_le_sum fun k _ ↦ hterm_bd k
      _ = 4 * ∑ k ∈ Finset.range (n + 1), R ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (2 * R ^ n) := mul_le_mul_of_nonneg_left (sum_range_pow_le_two_mul hR n) (by norm_num)
      _ = 8 * R ^ n := by ring
  have hnorm_fac : 0 < ‖2 * ρ * (1 - ρ)‖ :=
    norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hρ0) h1ρ)
  have hnorm_eq : ‖2 * ρ * (1 - ρ)‖ = 2 * ‖ρ * (1 - ρ)‖ := by
    rw [mul_assoc, norm_mul, Complex.norm_ofNat]
  rw [norm_mul, hnorm_eq] at hprod_bd
  have hdiv : ‖pairLiTerm n i‖ ≤ (4 * R ^ n) * ‖ρ * (1 - ρ)‖⁻¹ := by
    have h1 : 2 * ‖ρ * (1 - ρ)‖ * ‖pairLiTerm n i‖ ≤ 2 * (4 * R ^ n) := by linarith
    have h2 : ‖ρ * (1 - ρ)‖ * ‖pairLiTerm n i‖ ≤ 4 * R ^ n := by linarith
    have hpos_m : 0 < ‖ρ * (1 - ρ)‖ := norm_pos_iff.mpr (mul_ne_zero hρ0 h1ρ)
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hpos_m).mpr (by linarith)
  calc ‖pairLiTerm n i‖ ≤ (4 * R ^ n) * ‖ρ * (1 - ρ)‖⁻¹ := hdiv
    _ ≤ (4 * R ^ n) * (K * (‖ρ‖ ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (hK_bd i) (by positivity)
    _ = 4 * K * R ^ n * (‖ρ‖ ^ 2)⁻¹ := by ring

private lemma summable_pairLiTerm (n : ℕ) : Summable (pairLiTerm n) := by
  obtain ⟨R, hR, hR_bd⟩ := exists_norm_liZeroTransform_le
  obtain ⟨C, _, hbd⟩ := pairLiTerm_norm_le R hR hR_bd
  exact (Complex.summable_zetaZeroVal_inv_norm_sq.mul_left (C * R ^ n)).of_norm_bounded fun i ↦
    (hbd n i).trans_eq (by ring)

private lemma tsum_pairLiTerm_eq_liCoeff (n : ℕ) :
    ∑' i : Complex.ZetaZeroIdx, pairLiTerm n i = (liCoeff (n + 1) : ℂ) := by
  have hs := summable_pairLiTerm n
  have hre : (∑' i : Complex.ZetaZeroIdx, pairLiTerm n i).re = liCoeff (n + 1) := by
    have hmap := Complex.reCLM.map_tsum hs
    simp only [Complex.reCLM_apply] at hmap
    rw [hmap]
    have hterm : ∀ i : Complex.ZetaZeroIdx, (pairLiTerm n i).re =
        (1 / 2 : ℝ) * (liRealTerm (n + 1) i + liRealTerm (n + 1) (Complex.zetaZeroOneSub i)) :=
      fun i ↦ by
        simp [pairLiTerm, liRealTerm, Complex.zetaZeroVal_zetaZeroOneSub]
    simp_rw [hterm, tsum_mul_left]
    have hs1 := summable_liRealTerm (n + 1)
    have hs2 : Summable (fun i : Complex.ZetaZeroIdx ↦
        liRealTerm (n + 1) (Complex.zetaZeroOneSub i)) :=
      (Complex.zetaZeroOneSub.summable_iff).mpr hs1
    rw [hs1.tsum_add hs2, Complex.zetaZeroOneSub.tsum_eq]
    change (1 / 2 : ℝ) * (liCoeff (n + 1) + liCoeff (n + 1)) = liCoeff (n + 1)
    ring
  have him : (∑' i : Complex.ZetaZeroIdx, pairLiTerm n i).im = 0 := by
    have hmap := Complex.imCLM.map_tsum hs
    simp only [Complex.imCLM_apply] at hmap
    have hneg : ∀ i : Complex.ZetaZeroIdx,
        (pairLiTerm n (Complex.zetaZeroConj i)).im = -(pairLiTerm n i).im := fun i ↦ by
      have hconj : pairLiTerm n (Complex.zetaZeroConj i) = conj (pairLiTerm n i) := by
        rw [pairLiTerm, pairLiTerm, Complex.zetaZeroVal_zetaZeroConj]
        simp only [liComplexTerm, liZeroTransform, map_mul, map_div₀, map_one, map_sub,
          map_pow, map_add, map_ofNat]
      rw [hconj, Complex.conj_im]
    have him_eq : ∑' i : Complex.ZetaZeroIdx, (pairLiTerm n i).im =
        - ∑' i : Complex.ZetaZeroIdx, (pairLiTerm n i).im := by
      conv_lhs => rw [← Complex.zetaZeroConj.tsum_eq (fun i ↦ (pairLiTerm n i).im)]
      simp_rw [hneg, tsum_neg]
    have hzero : ∑' i : Complex.ZetaZeroIdx, (pairLiTerm n i).im = 0 := by linarith
    rw [hmap, hzero]
  exact Complex.ext hre him

private lemma one_sub_inv_sub_one_sub_eq {z ρ : ℂ} (hz1 : 1 - z ≠ 0) (hρ0 : ρ ≠ 0)
    (_h1wz : 1 - liZeroTransform ρ * z ≠ 0) (huρ : (1 - z)⁻¹ - (1 - ρ) ≠ 0) :
    (1 - z)⁻¹ - liZeroTransform ρ * (1 - liZeroTransform ρ * z)⁻¹ =
      (1 - z)⁻¹ ^ 2 * ((1 - z)⁻¹ - (1 - ρ))⁻¹ := by
  let u : ℂ := (1 - z)⁻¹
  have hu0 : u ≠ 0 := inv_ne_zero hz1
  have hz_eq : z = 1 - u⁻¹ := by dsimp [u]; field_simp [hz1]; ring
  have h1wz_eq : 1 - liZeroTransform ρ * z = (u - (1 - ρ)) / (ρ * u) := by
    rw [hz_eq, liZeroTransform]
    field_simp [hρ0, hu0]
    ring
  have huρ' : u - (1 - ρ) ≠ 0 := huρ
  change u - liZeroTransform ρ * (1 - liZeroTransform ρ * z)⁻¹ = u ^ 2 * (u - (1 - ρ))⁻¹
  rw [h1wz_eq, liZeroTransform]
  field_simp [hρ0, hu0, huρ']
  ring

private lemma hasSum_liGeneratingFun_on_ball :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball (0 : ℂ) r,
      HasSum (fun n : ℕ ↦ (liCoeff (n + 1) : ℂ) * z ^ n) (liGeneratingFun z) := by
  obtain ⟨R, hR, hR_bd⟩ := exists_norm_liZeroTransform_le
  obtain ⟨C, _, hpair_bd⟩ := pairLiTerm_norm_le R hR hR_bd
  have hR_pos : 0 < R := by linarith
  have hw_lower : ∀ i : Complex.ZetaZeroIdx, 1 / R ≤ ‖liZeroTransform (Complex.zetaZeroVal i)‖ := by
    intro i
    have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
    have hρ0 : Complex.zetaZeroVal i ≠ 0 := Complex.zetaZeroVal_ne_zero i
    have hρ1 : Complex.zetaZeroVal i ≠ 1 := fun h ↦ by
      have : (Complex.zetaZeroVal i).re = 1 := by rw [h]; simp
      linarith [hstrip.2.1]
    have hinv : liZeroTransform (Complex.zetaZeroVal (Complex.zetaZeroOneSub i)) =
        (liZeroTransform (Complex.zetaZeroVal i))⁻¹ := by
      rw [Complex.zetaZeroVal_zetaZeroOneSub]
      exact liZeroTransform_one_sub hρ0 hρ1
    have hle : ‖(liZeroTransform (Complex.zetaZeroVal i))⁻¹‖ ≤ R := by
      rw [← hinv]; exact hR_bd (Complex.zetaZeroOneSub i)
    rw [norm_inv] at hle
    have hw_pos : 0 < ‖liZeroTransform (Complex.zetaZeroVal i)‖ :=
      norm_pos_iff.mpr (liZeroTransform_ne_zero hρ1)
    rw [one_div]
    exact inv_le_of_inv_le₀ hw_pos hle
  refine ⟨1 / (2 * R), by positivity, fun z hz ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hz1 : 1 - z ≠ 0 := by
    intro h0
    have hz_eq : z = 1 := (sub_eq_zero.mp h0).symm
    have hR4 : 4 ≤ 2 * R := by linarith
    have hdiv4 : 1 / (2 * R) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hR4
    have hlt1 : ‖z‖ < 1 / 4 := by linarith
    rw [hz_eq, norm_one] at hlt1
    linarith
  have hξ_ne : TauCeti.LFunctions.zetaEntireCompletion ((1 - z)⁻¹) ≠ 0 := by
    intro hξ0
    let ρ₀ : Complex.ZetaZeroSupport :=
      ⟨(1 - z)⁻¹, (Complex.divisor_zetaEntireCompletion_ne_zero_iff _).mpr hξ0⟩
    let i : Complex.ZetaZeroIdx := ⟨ρ₀, ⟨0, Complex.zetaZeroMult_pos ρ₀⟩⟩
    have hval : Complex.zetaZeroVal i = (1 - z)⁻¹ := by
      simp [i, ρ₀, Complex.zetaZeroVal_def]
    have hzeq : z = liZeroTransform (Complex.zetaZeroVal i) := by
      rw [liZeroTransform, hval, one_div, inv_inv]
      ring
    have hge : 1 / R ≤ ‖z‖ := by rw [hzeq]; exact hw_lower i
    have hlt : 1 / (2 * R) < 1 / R := one_div_lt_one_div_of_lt hR_pos (by linarith)
    linarith
  have hs_ne_i : ∀ i : Complex.ZetaZeroIdx, (1 - z)⁻¹ ≠ Complex.zetaZeroVal i := by
    intro i h0
    exact hξ_ne (by rw [h0]; exact Complex.zetaEntireCompletion_zetaZeroVal i)
  have hs_ne_one_sub : ∀ i : Complex.ZetaZeroIdx, (1 - z)⁻¹ ≠ 1 - Complex.zetaZeroVal i := by
    intro i h0
    rw [← Complex.zetaZeroVal_zetaZeroOneSub i] at h0
    exact hs_ne_i (Complex.zetaZeroOneSub i) h0
  have hj_summable : Summable (fun p : Complex.ZetaZeroIdx × ℕ ↦ pairLiTerm p.2 p.1 * z ^ p.2) := by
    have hdom_z : Summable (fun n : ℕ ↦ (R * ‖z‖) ^ n) :=
      summable_geometric_of_lt_one (by positivity) (by
        calc R * ‖z‖ < R * (1 / (2 * R)) := mul_lt_mul_of_pos_left hz hR_pos
          _ = 1 / 2 := by field_simp [hR_pos.ne']
          _ < 1 := by norm_num)
    have hdom : Summable (fun p : Complex.ZetaZeroIdx × ℕ ↦
        (C * (‖Complex.zetaZeroVal p.1‖ ^ 2)⁻¹) * (R * ‖z‖) ^ p.2) :=
      (Complex.summable_zetaZeroVal_inv_norm_sq.mul_left C).mul_of_nonneg hdom_z
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    exact hdom.of_norm_bounded fun p ↦ by
      rw [norm_mul, norm_pow]
      calc ‖pairLiTerm p.2 p.1‖ * ‖z‖ ^ p.2
          ≤ (C * R ^ p.2 * (‖Complex.zetaZeroVal p.1‖ ^ 2)⁻¹) * ‖z‖ ^ p.2 :=
            mul_le_mul_of_nonneg_right (hpair_bd p.2 p.1) (by positivity)
        _ = (C * (‖Complex.zetaZeroVal p.1‖ ^ 2)⁻¹) * (R * ‖z‖) ^ p.2 := by
            rw [mul_pow]; ring
  have hsingle : ∀ i : Complex.ZetaZeroIdx,
      HasSum (fun n : ℕ ↦ pairLiTerm n i * z ^ n)
        ((1 - z)⁻¹ ^ 2 * ((1 / 2 : ℂ) * (((1 - z)⁻¹ - Complex.zetaZeroVal i)⁻¹ +
          ((1 - z)⁻¹ - (1 - Complex.zetaZeroVal i))⁻¹))) := by
    intro i
    let ρ := Complex.zetaZeroVal i
    have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
    have hρ0 : ρ ≠ 0 := Complex.zetaZeroVal_ne_zero i
    have hρ1 : ρ ≠ 1 := fun h ↦ by
      have : ρ.re = 1 := by rw [h]; simp
      linarith [hstrip.2.1]
    have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.symm
    let w := liZeroTransform ρ
    let w' := liZeroTransform (1 - ρ)
    have hwz_norm : ‖w * z‖ < 1 := by
      rw [norm_mul]
      calc ‖w‖ * ‖z‖ ≤ R * ‖z‖ := mul_le_mul_of_nonneg_right (hR_bd i) (norm_nonneg _)
        _ < R * (1 / (2 * R)) := mul_lt_mul_of_pos_left hz hR_pos
        _ = 1 / 2 := by field_simp [hR_pos.ne']
        _ < 1 := by norm_num
    have hw'z_norm : ‖w' * z‖ < 1 := by
      rw [norm_mul]
      have hw'_bd : ‖w'‖ ≤ R := by
        change ‖liZeroTransform (1 - Complex.zetaZeroVal i)‖ ≤ R
        rw [← Complex.zetaZeroVal_zetaZeroOneSub i]
        exact hR_bd (Complex.zetaZeroOneSub i)
      calc ‖w'‖ * ‖z‖ ≤ R * ‖z‖ := mul_le_mul_of_nonneg_right hw'_bd (norm_nonneg _)
        _ < R * (1 / (2 * R)) := mul_lt_mul_of_pos_left hz hR_pos
        _ = 1 / 2 := by field_simp [hR_pos.ne']
        _ < 1 := by norm_num
    have hz_norm : ‖z‖ < 1 := hz.trans (by
      calc 1 / (2 * R) ≤ 1 / 4 := by
            rw [one_div, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
        _ < 1 := by norm_num)
    have hs1 : HasSum (fun n : ℕ ↦ z ^ n) ((1 - z)⁻¹) :=
      hasSum_geometric_of_norm_lt_one hz_norm
    have hsw : HasSum (fun n : ℕ ↦ w * (w * z) ^ n) (w * (1 - w * z)⁻¹) :=
      (hasSum_geometric_of_norm_lt_one hwz_norm).mul_left w
    have hsw' : HasSum (fun n : ℕ ↦ w' * (w' * z) ^ n) (w' * (1 - w' * z)⁻¹) :=
      (hasSum_geometric_of_norm_lt_one hw'z_norm).mul_left w'
    have hterm1 : HasSum (fun n : ℕ ↦ liComplexTerm (n + 1) ρ * z ^ n)
        ((1 - z)⁻¹ - w * (1 - w * z)⁻¹) := by
      refine (hs1.sub hsw).congr_fun fun n ↦ ?_
      dsimp [liComplexTerm]
      change (1 - w ^ (n + 1)) * z ^ n = z ^ n - w * (w * z) ^ n
      rw [mul_pow, pow_succ']
      ring
    have hterm2 : HasSum (fun n : ℕ ↦ liComplexTerm (n + 1) (1 - ρ) * z ^ n)
        ((1 - z)⁻¹ - w' * (1 - w' * z)⁻¹) := by
      refine (hs1.sub hsw').congr_fun fun n ↦ ?_
      dsimp [liComplexTerm]
      change (1 - w' ^ (n + 1)) * z ^ n = z ^ n - w' * (w' * z) ^ n
      rw [mul_pow, pow_succ']
      ring
    have h1wz : 1 - w * z ≠ 0 := by
      intro h0
      have heq : ‖w * z‖ = 1 := by
        have : w * z = 1 := (sub_eq_zero.mp h0).symm
        rw [this, norm_one]
      linarith
    have h1w'z : 1 - w' * z ≠ 0 := by
      intro h0
      have heq : ‖w' * z‖ = 1 := by
        have : w' * z = 1 := (sub_eq_zero.mp h0).symm
        rw [this, norm_one]
      linarith
    have h_alg1 : (1 - z)⁻¹ - w * (1 - w * z)⁻¹ = (1 - z)⁻¹ ^ 2 * ((1 - z)⁻¹ - (1 - ρ))⁻¹ :=
      one_sub_inv_sub_one_sub_eq hz1 hρ0 h1wz (sub_ne_zero.mpr (hs_ne_one_sub i))
    have h_alg2 : (1 - z)⁻¹ - w' * (1 - w' * z)⁻¹ = (1 - z)⁻¹ ^ 2 * ((1 - z)⁻¹ - ρ)⁻¹ := by
      have hsub1 : (1 - z)⁻¹ - (1 - (1 - ρ)) ≠ 0 := by
        simpa [sub_sub_cancel] using sub_ne_zero.mpr (hs_ne_i i)
      simpa [sub_sub_cancel] using one_sub_inv_sub_one_sub_eq hz1 h1ρ h1w'z hsub1
    have hsum_pair := ((hterm1.add hterm2).mul_left (1 / 2 : ℂ))
    rw [h_alg1, h_alg2] at hsum_pair
    have hsum_pair' : HasSum (fun n : ℕ ↦ pairLiTerm n i * z ^ n)
        ((1 / 2 : ℂ) * ((1 - z)⁻¹ ^ 2 * ((1 - z)⁻¹ - (1 - ρ))⁻¹ +
          (1 - z)⁻¹ ^ 2 * ((1 - z)⁻¹ - ρ)⁻¹)) :=
      hsum_pair.congr_fun fun n ↦ by dsimp [pairLiTerm]; ring
    have hsum_eq : (1 / 2 : ℂ) * ((1 - z)⁻¹ ^ 2 * ((1 - z)⁻¹ - (1 - ρ))⁻¹ +
          (1 - z)⁻¹ ^ 2 * ((1 - z)⁻¹ - ρ)⁻¹) =
        (1 - z)⁻¹ ^ 2 * ((1 / 2 : ℂ) * (((1 - z)⁻¹ - Complex.zetaZeroVal i)⁻¹ +
          ((1 - z)⁻¹ - (1 - Complex.zetaZeroVal i))⁻¹)) := by
      change (1 / 2 : ℂ) * ((1 - z)⁻¹ ^ 2 * ((1 - z)⁻¹ - (1 - ρ))⁻¹ +
            (1 - z)⁻¹ ^ 2 * ((1 - z)⁻¹ - ρ)⁻¹) =
          (1 - z)⁻¹ ^ 2 * ((1 / 2 : ℂ) * (((1 - z)⁻¹ - ρ)⁻¹ + ((1 - z)⁻¹ - (1 - ρ))⁻¹))
      ring
    exact hsum_eq ▸ hsum_pair'
  have hrow_sum : Summable (fun n : ℕ ↦ (liCoeff (n + 1) : ℂ) * z ^ n) := by
    have hdom_z : Summable (fun n : ℕ ↦ (R * ‖z‖) ^ n) :=
      summable_geometric_of_lt_one (by positivity) (by
        calc R * ‖z‖ < R * (1 / (2 * R)) := mul_lt_mul_of_pos_left hz hR_pos
          _ = 1 / 2 := by field_simp [hR_pos.ne']
          _ < 1 := by norm_num)
    have hS : 0 ≤ ∑' i : Complex.ZetaZeroIdx, (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ :=
      tsum_nonneg fun _ ↦ by positivity
    have hnorm_row : ∀ n : ℕ, ‖(liCoeff (n + 1) : ℂ) * z ^ n‖ ≤
        (C * ∑' i : Complex.ZetaZeroIdx, (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹) * (R * ‖z‖) ^ n := by
      intro n
      rw [← tsum_pairLiTerm_eq_liCoeff n, norm_mul, norm_pow]
      have hts : ‖∑' i : Complex.ZetaZeroIdx, pairLiTerm n i‖ ≤
          ∑' i : Complex.ZetaZeroIdx, (C * R ^ n * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹) :=
        norm_tsum_le_tsum_norm (summable_pairLiTerm n).norm |>.trans
          ((summable_pairLiTerm n).norm.tsum_le_tsum (fun i ↦ hpair_bd n i)
            (Complex.summable_zetaZeroVal_inv_norm_sq.mul_left (C * R ^ n)))
      rw [tsum_mul_left] at hts
      calc ‖∑' i : Complex.ZetaZeroIdx, pairLiTerm n i‖ * ‖z‖ ^ n
          ≤ (C * R ^ n * ∑' i, (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹) * ‖z‖ ^ n :=
            mul_le_mul_of_nonneg_right hts (by positivity)
        _ = (C * ∑' i, (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹) * (R * ‖z‖) ^ n := by
            rw [mul_pow]; ring
    exact (hdom_z.mul_left _).of_norm_bounded hnorm_row
  refine (Summable.hasSum_iff hrow_sum).mpr ?_
  calc ∑' n : ℕ, (liCoeff (n + 1) : ℂ) * z ^ n
      = ∑' n : ℕ, ∑' i : Complex.ZetaZeroIdx, pairLiTerm n i * z ^ n := by
        refine tsum_congr fun n ↦ ?_
        rw [← tsum_pairLiTerm_eq_liCoeff n, tsum_mul_right]
    _ = ∑' i : Complex.ZetaZeroIdx, ∑' n : ℕ, pairLiTerm n i * z ^ n :=
        (Summable.tsum_comm hj_summable.prod_symm).symm
    _ = ∑' i : Complex.ZetaZeroIdx,
          ((1 - z)⁻¹ ^ 2 * ((1 / 2 : ℂ) * (((1 - z)⁻¹ - Complex.zetaZeroVal i)⁻¹ +
            ((1 - z)⁻¹ - (1 - Complex.zetaZeroVal i))⁻¹))) :=
        tsum_congr fun i ↦ (hsingle i).tsum_eq
    _ = liGeneratingFun z := by
        rw [liGeneratingFun]
        exact ((Complex.hasSum_logDeriv_zetaEntireCompletion hξ_ne).mul_left
          ((1 - z)⁻¹ ^ 2)).tsum_eq

theorem hasFPowerSeriesAt_liGeneratingFun :
    HasFPowerSeriesAt liGeneratingFun
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (liCoeff (n + 1) : ℂ)) 0 := by
  obtain ⟨r, hr, hball⟩ := hasSum_liGeneratingFun_on_ball
  rw [hasFPowerSeriesAt_iff']
  filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz
  simpa only [sub_zero, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm (z ^ _)]
    using hball z hz

theorem liCoeff_succ_eq_iteratedDeriv (n : ℕ) :
    (liCoeff (n + 1) : ℂ) = iteratedDeriv n liGeneratingFun 0 / (n.factorial : ℂ) := by
  have hp1 := hasFPowerSeriesAt_liGeneratingFun
  have hp2 := hp1.analyticAt.hasFPowerSeriesAt
  have heq := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff n)
    (hp1.eq_formalMultilinearSeries hp2)
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using heq

theorem liCoeff_succ_eq_iteratedDeriv_re (n : ℕ) :
    liCoeff (n + 1) = (iteratedDeriv n liGeneratingFun 0).re / (n.factorial : ℝ) := by
  have h := congrArg Complex.re (liCoeff_succ_eq_iteratedDeriv n)
  have hfact : (n.factorial : ℂ) = ((n.factorial : ℝ) : ℂ) := by push_cast; rfl
  rw [Complex.ofReal_re, hfact, Complex.div_ofReal_re] at h
  exact h

/-! ### 4. Forward Strict Positivity under RH -/

private lemma arctan_le_self {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · have hcont : ContinuousOn Real.arctan (Set.Icc 0 x) :=
      Real.continuous_arctan.continuousOn
    have hderiv : ∀ t ∈ Set.Ioo 0 x, HasDerivAt Real.arctan (1 / (1 + t ^ 2)) t :=
      fun t _ ↦ Real.hasDerivAt_arctan t
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope Real.arctan _ hx_pos hcont hderiv
    rw [Real.arctan_zero, sub_zero, sub_zero] at hslope
    have hle1 : 1 / (1 + c ^ 2) ≤ (1 : ℝ) := by
      rw [div_le_one (by positivity)]; linarith [sq_nonneg c]
    have hdiv : Real.arctan x / x ≤ 1 := hslope.symm ▸ hle1
    exact (div_le_one hx_pos).mp hdiv

theorem liRealTerm_nonneg_of_norm_eq_one {n : ℕ} {ρ : ℂ} (h : ‖liZeroTransform ρ‖ = 1) :
    0 ≤ (liComplexTerm n ρ).re := by
  rw [liComplexTerm, Complex.sub_re, Complex.one_re, sub_nonneg]
  calc ((liZeroTransform ρ) ^ n).re ≤ ‖(liZeroTransform ρ) ^ n‖ := Complex.re_le_norm _
    _ = ‖liZeroTransform ρ‖ ^ n := norm_pow _ _
    _ = 1 := by rw [h, one_pow]

theorem liCoeff_pos_of_rh (hRH : RiemannHypothesis) {n : ℕ} (hn : 1 ≤ n) :
    0 < liCoeff n := by
  have hnonneg : ∀ i : Complex.ZetaZeroIdx, 0 ≤ liRealTerm n i := fun i ↦ by
    apply liRealTerm_nonneg_of_norm_eq_one
    exact (norm_liZeroTransform_eq_one_iff (Complex.zetaZeroVal_ne_zero i)).mpr
      (Complex.zetaZeroVal_re_eq_half_of_rh hRH i)
  obtain ⟨k, hk⟩ := (Filter.tendsto_atTop_atTop.mp Complex.tendsto_zetaZeroPosOrd_atTop)
    (2 * (n : ℝ) + 1)
  let i₀ : Complex.ZetaZeroIdx := (Complex.upperHalfZetaZeroEquivNat k).1
  let ρ : ℂ := Complex.zetaZeroVal i₀
  let t : ℝ := Complex.zetaZeroPosOrd k
  have ht_eq : ρ.im = t := rfl
  have hk' : 2 * (n : ℝ) + 1 ≤ t := hk k le_rfl
  have ht_gt : 2 * (n : ℝ) < t := by linarith
  have h2t : 2 < t := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hre : ρ.re = 1 / 2 := Complex.zetaZeroVal_re_eq_half_of_rh hRH i₀
  let w : ℂ := liZeroTransform ρ
  have hw_norm : ‖w‖ = 1 :=
    (norm_liZeroTransform_eq_one_iff (Complex.zetaZeroVal_ne_zero i₀)).mpr hre
  have hnormsq_ρ : Complex.normSq ρ = t ^ 2 + 1 / 4 := by
    rw [Complex.normSq_apply, hre, ht_eq]; ring
  have hw_re : w.re = (t ^ 2 - 1 / 4) / (t ^ 2 + 1 / 4) := by
    dsimp [w, liZeroTransform]
    rw [one_div, Complex.inv_re, hnormsq_ρ, hre]
    have hden_ne : t ^ 2 + 1 / 4 ≠ 0 := by positivity
    field_simp [hden_ne]
    ring
  have hw_im : w.im = t / (t ^ 2 + 1 / 4) := by
    dsimp [w, liZeroTransform]
    rw [one_div, Complex.inv_im, hnormsq_ρ, ht_eq]
    ring
  have hw_re_pos : 0 < w.re := by
    rw [hw_re]
    have hnum_pos : 0 < t ^ 2 - 1 / 4 := by nlinarith
    positivity
  have hw_im_pos : 0 < w.im := by rw [hw_im]; positivity
  let θ : ℝ := Real.arctan (w.im / w.re)
  have hθ_pos : 0 < θ := Real.arctan_pos.mpr (div_pos hw_im_pos hw_re_pos)
  have hθ_lt : (n : ℝ) * θ < Real.pi := by
    have hθ_le : θ ≤ w.im / w.re := arctan_le_self (div_nonneg hw_im_pos.le hw_re_pos.le)
    have hrat_eq : w.im / w.re = t / (t ^ 2 - 1 / 4) := by
      rw [hw_re, hw_im]
      have hden1 : t ^ 2 + 1 / 4 ≠ 0 := by positivity
      have hden2 : t ^ 2 - 1 / 4 ≠ 0 := by nlinarith
      field_simp [hden1, hden2]
    have hrat_lt : t / (t ^ 2 - 1 / 4) < 2 / t := by
      have hden : t ^ 2 / 2 < t ^ 2 - 1 / 4 := by nlinarith
      calc t / (t ^ 2 - 1 / 4) < t / (t ^ 2 / 2) :=
            div_lt_div_of_pos_left (by linarith) (by positivity) hden
        _ = 2 / t := by field_simp [show t ≠ 0 by linarith]
    have hθ_n : (n : ℝ) * θ < 1 := by
      calc (n : ℝ) * θ ≤ (n : ℝ) * (w.im / w.re) :=
            mul_le_mul_of_nonneg_left hθ_le (Nat.cast_nonneg _)
        _ = (n : ℝ) * (t / (t ^ 2 - 1 / 4)) := by rw [hrat_eq]
        _ < (n : ℝ) * (2 / t) := mul_lt_mul_of_pos_left hrat_lt (by positivity)
        _ = (2 * (n : ℝ)) / t := by ring
        _ < 1 := (div_lt_one (by linarith)).mpr ht_gt
    exact hθ_n.trans (by linarith [Real.pi_gt_three])
  have hw_exp : w = Complex.exp ((θ : ℂ) * Complex.I) := by
    have hsq1 : w.re ^ 2 + w.im ^ 2 = 1 := by
      calc w.re ^ 2 + w.im ^ 2 = w.re * w.re + w.im * w.im := by ring
        _ = Complex.normSq w := (Complex.normSq_apply w).symm
        _ = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
        _ = 1 := by rw [hw_norm, one_pow]
    have hsqrt : Real.sqrt (1 + (w.im / w.re) ^ 2) = 1 / w.re := by
      have heq : 1 + (w.im / w.re) ^ 2 = (1 / w.re) ^ 2 := by
        field_simp [hw_re_pos.ne']
        nlinarith [hsq1]
      rw [heq, Real.sqrt_sq (by positivity)]
    have hcos : Real.cos θ = w.re := by
      dsimp [θ]
      rw [Real.cos_arctan, hsqrt]
      field_simp [hw_re_pos.ne']
    have hsin : Real.sin θ = w.im := by
      dsimp [θ]
      rw [Real.sin_arctan, hsqrt]
      field_simp [hw_re_pos.ne']
    rw [Complex.exp_mul_I, ← Complex.re_add_im w, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      hcos, hsin]
  have hwn_re : (w ^ n).re = Real.cos ((n : ℝ) * θ) := by
    rw [hw_exp, ← Complex.exp_nat_mul]
    have harg : (n : ℂ) * ((θ : ℂ) * Complex.I) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  have hpos_i0 : 0 < liRealTerm n i₀ := by
    rw [liRealTerm, liComplexTerm, Complex.sub_re, Complex.one_re]
    change 0 < 1 - (w ^ n).re
    rw [hwn_re]
    have hcos_lt : Real.cos ((n : ℝ) * θ) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨(mul_pos (by positivity) hθ_pos).le, hθ_lt.le⟩ (mul_pos (by positivity) hθ_pos)
    simpa only [Real.cos_zero, sub_pos] using hcos_lt
  exact (summable_liRealTerm n).tsum_pos hnonneg i₀ hpos_i0

theorem liCoeff_nonneg_of_rh (hRH : RiemannHypothesis) (n : ℕ) :
    0 ≤ liCoeff n := by
  cases n with
  | zero => rw [liCoeff_zero]
  | succ m => exact (liCoeff_pos_of_rh hRH (Nat.succ_pos m)).le

/-! ### 5. Simultaneous Box-Pigeonhole Converse and Equivalent Formulations -/

private lemma exists_unitCircle_simultaneous_re_ge_half {F : Type*} [Fintype F]
    (u : F → ℂ) (hu : ∀ i : F, ‖u i‖ = 1) {N₀ : ℕ} (_hN₀ : 1 ≤ N₀) :
    ∃ n : ℕ, N₀ ≤ n ∧ ∀ i : F, (1 / 2 : ℝ) ≤ (u i ^ n).re := by
  let box8 : ℝ → Fin 8 := fun x ↦ ⟨min 7 (Nat.floor (4 * (x + 1))), by omega⟩
  have hbox8_diff : ∀ {x y : ℝ}, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 →
      box8 x = box8 y → |x - y| ≤ 1 / 4 := by
    intro x y hx0 hx1 hy0 hy1 hbox
    have hk_eq : min 7 (Nat.floor (4 * (x + 1))) = min 7 (Nat.floor (4 * (y + 1))) :=
      Fin.mk.inj hbox
    by_cases h7 : min 7 (Nat.floor (4 * (x + 1))) < 7
    · have hflx : Nat.floor (4 * (x + 1)) = min 7 (Nat.floor (4 * (x + 1))) := by omega
      have hfly : Nat.floor (4 * (y + 1)) = min 7 (Nat.floor (4 * (x + 1))) := by omega
      have hx_ge : (Nat.floor (4 * (x + 1)) : ℝ) ≤ 4 * (x + 1) := Nat.floor_le (by linarith)
      have hx_lt : 4 * (x + 1) < (Nat.floor (4 * (x + 1)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hy_ge : (Nat.floor (4 * (y + 1)) : ℝ) ≤ 4 * (y + 1) := Nat.floor_le (by linarith)
      have hy_lt : 4 * (y + 1) < (Nat.floor (4 * (y + 1)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      rw [hflx] at hx_ge hx_lt
      rw [hfly] at hy_ge hy_lt
      rw [abs_le]; constructor <;> linarith
    · have h7x : 7 ≤ Nat.floor (4 * (x + 1)) := by omega
      have h7y : 7 ≤ Nat.floor (4 * (y + 1)) := by omega
      have hx_ge : (7 : ℝ) ≤ 4 * (x + 1) :=
        (by norm_num : (7 : ℝ) ≤ ((7 : ℕ) : ℝ)).trans
          ((Nat.cast_le.mpr h7x).trans (Nat.floor_le (by linarith)))
      have hy_ge : (7 : ℝ) ≤ 4 * (y + 1) :=
        (by norm_num : (7 : ℝ) ≤ ((7 : ℕ) : ℝ)).trans
          ((Nat.cast_le.mpr h7y).trans (Nat.floor_le (by linarith)))
      rw [abs_le]; constructor <;> linarith
  classical
  let B : ℕ := 64 ^ Fintype.card F + 1
  let mapB : Fin B → (F → Fin 8 × Fin 8) := fun m i ↦
    (box8 (u i ^ (m.1 * N₀)).re, box8 (u i ^ (m.1 * N₀)).im)
  have hcard : Fintype.card (F → Fin 8 × Fin 8) < Fintype.card (Fin B) := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    norm_num [B]
  obtain ⟨m₁, m₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt mapB hcard
  have hdiff_pow : ∀ (a b : ℕ) (ha : a < B) (hb : b < B), a < b →
      ∃ n : ℕ, N₀ ≤ n ∧ ∀ i : F,
        mapB ⟨a, ha⟩ i = mapB ⟨b, hb⟩ i → (1 / 2 : ℝ) ≤ (u i ^ n).re := by
    intro a b ha hb hab
    let k : ℕ := b - a
    have hk1 : 1 ≤ k := by omega
    refine ⟨k * N₀, Nat.le_mul_of_pos_left N₀ hk1, fun i hi_eq ↦ ?_⟩
    have ha_norm : ‖u i ^ (a * N₀)‖ = 1 := by rw [norm_pow, hu i, one_pow]
    have hb_norm : ‖u i ^ (b * N₀)‖ = 1 := by rw [norm_pow, hu i, one_pow]
    let z₁ : ℂ := u i ^ (a * N₀)
    let z₂ : ℂ := u i ^ (b * N₀)
    have hre1 : |z₁.re| ≤ 1 := (Complex.abs_re_le_norm z₁).trans ha_norm.le
    have him1 : |z₁.im| ≤ 1 := (Complex.abs_im_le_norm z₁).trans ha_norm.le
    have hre2 : |z₂.re| ≤ 1 := (Complex.abs_re_le_norm z₂).trans hb_norm.le
    have him2 : |z₂.im| ≤ 1 := (Complex.abs_im_le_norm z₂).trans hb_norm.le
    have hre_diff : |z₁.re - z₂.re| ≤ 1 / 4 := by
      have hbox_re : box8 z₁.re = box8 z₂.re := congrArg Prod.fst hi_eq
      exact hbox8_diff (abs_le.mp hre1).1 (abs_le.mp hre1).2
        (abs_le.mp hre2).1 (abs_le.mp hre2).2 hbox_re
    have him_diff : |z₁.im - z₂.im| ≤ 1 / 4 := by
      have hbox_im : box8 z₁.im = box8 z₂.im := congrArg Prod.snd hi_eq
      exact hbox8_diff (abs_le.mp him1).1 (abs_le.mp him1).2
        (abs_le.mp him2).1 (abs_le.mp him2).2 hbox_im
    have hz_eq : z₂ = z₁ * u i ^ (k * N₀) := by
      dsimp [z₁, z₂]
      rw [← pow_add, show a * N₀ + k * N₀ = (a + k) * N₀ by ring, show a + k = b by omega]
    have hz1_ne : z₁ ≠ 0 := by
      intro h0
      change ‖z₁‖ = 1 at ha_norm
      rw [h0, norm_zero] at ha_norm
      norm_num at ha_norm
    have hinv_conj : z₁⁻¹ = conj z₁ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, ha_norm, one_pow, inv_one]
      simp
    have hpow_eq : u i ^ (k * N₀) = z₂ * conj z₁ := by
      calc u i ^ (k * N₀) = z₂ * z₁⁻¹ := by rw [hz_eq]; field_simp [hz1_ne]
        _ = z₂ * conj z₁ := by rw [hinv_conj]
    have hprod_re : (u i ^ (k * N₀)).re = z₁.re * z₂.re + z₁.im * z₂.im := by
      rw [hpow_eq, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hsq1 : z₁.re ^ 2 + z₁.im ^ 2 = 1 := by
      calc z₁.re ^ 2 + z₁.im ^ 2 = Complex.normSq z₁ := by rw [Complex.normSq_apply]; ring
        _ = ‖z₁‖ ^ 2 := Complex.normSq_eq_norm_sq z₁
        _ = 1 := by rw [ha_norm, one_pow]
    have hsq2 : z₂.re ^ 2 + z₂.im ^ 2 = 1 := by
      calc z₂.re ^ 2 + z₂.im ^ 2 = Complex.normSq z₂ := by rw [Complex.normSq_apply]; ring
        _ = ‖z₂‖ ^ 2 := Complex.normSq_eq_norm_sq z₂
        _ = 1 := by rw [hb_norm, one_pow]
    have hdiff_sq : (z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2 ≤ 1 / 8 := by
      have h1 : (z₁.re - z₂.re) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre_diff 2
      have h2 : (z₁.im - z₂.im) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him_diff 2
      linarith
    linarith [show (z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2 =
        2 - 2 * (z₁.re * z₂.re + z₁.im * z₂.im) by nlinarith [hsq1, hsq2]]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hm | hm
  · obtain ⟨n, hn, hre⟩ := hdiff_pow m₁.1 m₂.1 m₁.2 m₂.2 hm
    exact ⟨n, hn, fun i ↦ hre i (by simpa using congrFun heq i)⟩
  · obtain ⟨n, hn, hre⟩ := hdiff_pow m₂.1 m₁.1 m₂.2 m₁.2 hm
    exact ⟨n, hn, fun i ↦ hre i (by simpa using (congrFun heq i).symm)⟩

private lemma finite_norm_liZeroTransform_ge {r : ℝ} (hr : 1 < r) :
    {i : Complex.ZetaZeroIdx | r ≤ ‖liZeroTransform (Complex.zetaZeroVal i)‖}.Finite := by
  let T : ℝ := 1 / Real.sqrt (r ^ 2 - 1)
  refine (Complex.finite_zetaZeroIdx_norm_le T).subset fun i hi ↦ ?_
  change r ≤ ‖liZeroTransform (Complex.zetaZeroVal i)‖ at hi
  change ‖Complex.zetaZeroVal i‖ ≤ T
  have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
  have hρ0 : Complex.zetaZeroVal i ≠ 0 := Complex.zetaZeroVal_ne_zero i
  have hρ_pos : 0 < ‖Complex.zetaZeroVal i‖ := norm_pos_iff.mpr hρ0
  have hsq : r ^ 2 ≤ 1 + (1 - 2 * (Complex.zetaZeroVal i).re) / ‖Complex.zetaZeroVal i‖ ^ 2 := by
    rw [← norm_sq_liZeroTransform hρ0]
    exact pow_le_pow_left₀ (by positivity) hi 2
  have hnum : 1 - 2 * (Complex.zetaZeroVal i).re < 1 := by linarith [hstrip.1]
  have hlt : r ^ 2 - 1 < 1 / ‖Complex.zetaZeroVal i‖ ^ 2 := by
    calc r ^ 2 - 1 ≤ (1 - 2 * (Complex.zetaZeroVal i).re) / ‖Complex.zetaZeroVal i‖ ^ 2 := by
          linarith
      _ < 1 / ‖Complex.zetaZeroVal i‖ ^ 2 :=
          div_lt_div_of_pos_right hnum (sq_pos_of_pos hρ_pos)
  have hρ_sq_lt : ‖Complex.zetaZeroVal i‖ ^ 2 < 1 / (r ^ 2 - 1) := by
    rw [lt_div_iff₀ (by nlinarith : 0 < r ^ 2 - 1)]
    have : (r ^ 2 - 1) * ‖Complex.zetaZeroVal i‖ ^ 2 < 1 :=
      (lt_div_iff₀ (sq_pos_of_pos hρ_pos)).mp hlt
    linarith
  have hT_sq : 1 / (r ^ 2 - 1) = T ^ 2 := by
    dsimp [T]; rw [div_pow, one_pow, Real.sq_sqrt (by nlinarith)]
  rw [hT_sq] at hρ_sq_lt
  exact (Real.lt_sqrt_of_sq_lt hρ_sq_lt).le.trans (by
    rw [Real.sqrt_sq (by dsimp [T]; positivity)])

private lemma exists_nat_mul_rpow_le {r₂ M K_target : ℝ}
    (hr₂ : 0 < r₂) (hr₂M : r₂ < M) (hK : 0 < K_target) :
    ∃ N₀ : ℕ, 6 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → (n : ℝ) ^ 2 * (r₂ / M) ^ n ≤ K_target := by
  have hratio_gt1 : 1 < M / r₂ := (one_lt_div hr₂).mpr hr₂M
  let δ : ℝ := M / r₂ - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hratio_gt1
  let K_den : ℝ := 24 / (K_target * δ ^ 3)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt K_den
  refine ⟨max 6 N₁, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn6 : 6 ≤ n := (le_max_left _ _).trans hn
  have hnN1 : N₁ ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hch3_lower : (n : ℝ) ^ 3 / 24 ≤ (Nat.choose n 3 : ℝ) := by
    have hnat : n ^ 3 ≤ 24 * Nat.choose n 3 := by
      have hid : 6 * Nat.choose n 3 = n * (n - 1) * (n - 2) := by
        have h := Nat.descFactorial_eq_factorial_mul_choose n 3
        have hid' : 6 * Nat.choose n 3 = (n - 2) * ((n - 1) * n) := by
          simpa [Nat.descFactorial_succ, Nat.factorial_succ] using h.symm
        linarith
      have h1 : n ≤ 2 * (n - 1) := by omega
      have h2 : n ≤ 2 * (n - 2) := by omega
      calc n ^ 3 = n * n * n := by ring
        _ ≤ n * (2 * (n - 1)) * (2 * (n - 2)) := by
            exact Nat.mul_le_mul (Nat.mul_le_mul_left n h1) h2
        _ = 4 * (n * (n - 1) * (n - 2)) := by ring
        _ = 4 * (6 * Nat.choose n 3) := by rw [hid]
        _ = 24 * Nat.choose n 3 := by ring
    have hR : (n : ℝ) ^ 3 ≤ 24 * (Nat.choose n 3 : ℝ) := by exact_mod_cast hnat
    linarith
  have hpow_ge : (n : ℝ) ^ 3 * δ ^ 3 / 24 ≤ (M / r₂) ^ n := by
    have hbin : (1 + δ) ^ n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * δ ^ k := by
      rw [add_comm (1 : ℝ) δ, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, mul_comm]
    have h3mem : 3 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hle_sum : (Nat.choose n 3 : ℝ) * δ ^ 3 ≤ (1 + δ) ^ n := by
      rw [hbin]
      exact Finset.single_le_sum (f := fun k : ℕ ↦ (n.choose k : ℝ) * δ ^ k)
        (fun k _ ↦ by positivity) h3mem
    have h1δ : 1 + δ = M / r₂ := by dsimp [δ]; ring
    rw [h1δ] at hle_sum
    calc (n : ℝ) ^ 3 * δ ^ 3 / 24 = ((n : ℝ) ^ 3 / 24) * δ ^ 3 := by ring
      _ ≤ (Nat.choose n 3 : ℝ) * δ ^ 3 := mul_le_mul_of_nonneg_right hch3_lower (by positivity)
      _ ≤ (M / r₂) ^ n := hle_sum
  have hrm_eq : (r₂ / M) ^ n = ((M / r₂) ^ n)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hrm_eq, ← div_eq_mul_inv]
  have hden_pos : 0 < (n : ℝ) ^ 3 * δ ^ 3 / 24 := by positivity
  have hK_den_pos : 0 < K_den := by positivity
  have hN1_pos : (0 : ℝ) < N₁ := hK_den_pos.trans hN₁
  calc (n : ℝ) ^ 2 / (M / r₂) ^ n ≤ (n : ℝ) ^ 2 / ((n : ℝ) ^ 3 * δ ^ 3 / 24) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hpow_ge
    _ = 24 / ((n : ℝ) * δ ^ 3) := by field_simp [hn_pos.ne', hδ_pos.ne']
    _ ≤ 24 / ((N₁ : ℝ) * δ ^ 3) := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hnN1) (by positivity))
    _ ≤ K_target := by
        have hK_lt : K_den < N₁ := hN₁
        have hprod : 24 < K_target * (δ ^ 3 * (N₁ : ℝ)) := by
          dsimp [K_den] at hK_lt
          have hden : 0 < K_target * δ ^ 3 := mul_pos hK (pow_pos hδ_pos 3)
          have := (div_lt_iff₀ hden).mp hK_lt
          linarith
        exact (div_le_iff₀ (mul_pos hN1_pos (pow_pos hδ_pos 3))).mpr (by linarith)

private lemma exists_pow_ge_linear {M C_max : ℝ}
    (hM1 : 1 < M) (hC : 0 < C_max) (N₀ : ℕ) (B₀ : ℝ) :
    ∃ N₂ : ℕ, max 1 N₀ ≤ N₂ ∧ ∀ n : ℕ, N₂ ≤ n → B₀ ≤ (C_max / 2) * M ^ n := by
  let δM : ℝ := M - 1
  have hδM : 0 < δM := sub_pos.mpr hM1
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max (max 1 N₀ : ℝ) (2 * max B₀ 0 / (C_max * δM)))
  refine ⟨max (max 1 N₀) N₂, le_max_left _ _, fun n hn ↦ ?_⟩
  have hpowM : 1 + (n : ℝ) * δM ≤ M ^ n := by
    have h := one_add_mul_le_pow (show -2 ≤ δM by linarith) n
    simpa [show 1 + δM = M by dsimp [δM]; ring] using h
  have hN2_ge : (2 * max B₀ 0 / (C_max * δM)) < (n : ℝ) := by
    have h1 : (2 * max B₀ 0 / (C_max * δM)) < (N₂ : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hN₂
    exact h1.trans_le (by exact_mod_cast (le_max_right _ _).trans hn)
  have hB0 : 2 * max B₀ 0 ≤ C_max * δM * (n : ℝ) := by
    linarith [(div_lt_iff₀ (mul_pos hC hδM)).mp hN2_ge]
  calc B₀ ≤ max B₀ 0 := le_max_left _ _
    _ ≤ (C_max / 2) * ((n : ℝ) * δM) := by linarith
    _ ≤ (C_max / 2) * M ^ n := by
        gcongr
        linarith

theorem exists_liCoeff_lt_of_not_rh (hNRH : ¬ RiemannHypothesis) (B : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ liCoeff n < B := by
  have hnot_all : ¬ ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).re = 1 / 2 :=
    fun hall ↦ hNRH (riemannHypothesis_iff_forall_zetaZeroVal_re_eq_half.mpr hall)
  push Not at hnot_all
  obtain ⟨j₀, hj₀⟩ := hnot_all
  have exists_lt_half : ∃ i₀ : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i₀).re < 1 / 2 := by
    rcases lt_or_gt_of_ne hj₀ with hlt | hgt
    · exact ⟨j₀, hlt⟩
    · refine ⟨Complex.zetaZeroOneSub j₀, ?_⟩
      rw [Complex.zetaZeroVal_zetaZeroOneSub, Complex.sub_re, Complex.one_re]
      linarith
  obtain ⟨i₀, hi₀⟩ := exists_lt_half
  have hi₀_gt1 : 1 < ‖liZeroTransform (Complex.zetaZeroVal i₀)‖ :=
    (one_lt_norm_liZeroTransform_iff (Complex.zetaZeroVal_ne_zero i₀)).mpr hi₀
  let r₁ : ℝ := (1 + ‖liZeroTransform (Complex.zetaZeroVal i₀)‖) / 2
  have hr₁_eq : r₁ = (1 + ‖liZeroTransform (Complex.zetaZeroVal i₀)‖) / 2 := rfl
  have hr₁ : 1 < r₁ := by linarith [hr₁_eq]
  have hfin_r₁ := finite_norm_liZeroTransform_ge hr₁
  let S : Finset Complex.ZetaZeroIdx := hfin_r₁.toFinset
  have hi₀S : i₀ ∈ S := hfin_r₁.mem_toFinset.mpr (by
    change r₁ ≤ ‖liZeroTransform (Complex.zetaZeroVal i₀)‖
    linarith [hr₁_eq])
  obtain ⟨i_max, hi_max_S, hi_max⟩ :=
    S.exists_max_image (fun i ↦ ‖liZeroTransform (Complex.zetaZeroVal i)‖) ⟨i₀, hi₀S⟩
  let M : ℝ := ‖liZeroTransform (Complex.zetaZeroVal i_max)‖
  have hM1 : 1 < M := lt_of_lt_of_le hi₀_gt1 (hi_max i₀ hi₀S)
  let F_max : Finset Complex.ZetaZeroIdx :=
    S.filter fun i ↦ ‖liZeroTransform (Complex.zetaZeroVal i)‖ = M
  have hF_ne : F_max.Nonempty := ⟨i_max, Finset.mem_filter.mpr ⟨hi_max_S, rfl⟩⟩
  have hF_sub : F_max ⊆ S := Finset.filter_subset _ _
  let S_rest : Finset Complex.ZetaZeroIdx := S \ F_max
  let M' : ℝ :=
    if h : S_rest.Nonempty then
      max r₁ ‖liZeroTransform (Complex.zetaZeroVal (S_rest.exists_max_image
        (fun i ↦ ‖liZeroTransform (Complex.zetaZeroVal i)‖) h).choose)‖
    else r₁
  have hM'_lt : M' < M := by
    dsimp [M']
    split_ifs with hs
    · refine max_lt ?_ ?_
      · have hr₁_lt : r₁ < ‖liZeroTransform (Complex.zetaZeroVal i₀)‖ := by linarith [hr₁_eq]
        exact lt_of_lt_of_le hr₁_lt (hi_max i₀ hi₀S)
      have hspec := (S_rest.exists_max_image
        (fun i ↦ ‖liZeroTransform (Complex.zetaZeroVal i)‖) hs).choose_spec
      have hmem_S := (Finset.mem_sdiff.mp hspec.1).1
      have hnot := (Finset.mem_sdiff.mp hspec.1).2
      have hleM := hi_max _ hmem_S
      have hneM : ‖liZeroTransform (Complex.zetaZeroVal _)‖ ≠ M := fun heq ↦
        hnot (Finset.mem_filter.mpr ⟨hmem_S, heq⟩)
      exact lt_of_le_of_ne hleM hneM
    · linarith [hi_max i₀ hi₀S, hr₁_eq]
  have hr1_le_M' : r₁ ≤ M' := by
    dsimp [M']
    split_ifs <;> [exact le_max_left _ _; exact le_rfl]
  let r₂ : ℝ := (M' + M) / 2
  have hr₂_eq : r₂ = (M' + M) / 2 := rfl
  have hr₂_gt1 : 1 < r₂ := by linarith [hr₂_eq]
  have hr₂_pos : 0 < r₂ := by linarith
  have hr₂_ltM : r₂ < M := by linarith [hr₂_eq]
  have hr₂_geM' : M' ≤ r₂ := by linarith [hr₂_eq]
  have hnonmax_le : ∀ i : Complex.ZetaZeroIdx, i ∉ F_max →
      ‖liZeroTransform (Complex.zetaZeroVal i)‖ ≤ r₂ := fun i hi ↦ by
    by_cases hiS : i ∈ S
    · have hi_rest : i ∈ S_rest := Finset.mem_sdiff.mpr ⟨hiS, hi⟩
      dsimp [M'] at hr₂_geM'
      have hs : S_rest.Nonempty := ⟨i, hi_rest⟩
      split_ifs at hr₂_geM'
      have hspec := (S_rest.exists_max_image
        (fun j ↦ ‖liZeroTransform (Complex.zetaZeroVal j)‖) hs).choose_spec
      exact (hspec.2 i hi_rest).trans ((le_max_right _ _).trans hr₂_geM')
    · have hlt_r₁ : ‖liZeroTransform (Complex.zetaZeroVal i)‖ < r₁ := by
        by_contra hge
        exact hiS (hfin_r₁.mem_toFinset.mpr (by
          change r₁ ≤ ‖liZeroTransform (Complex.zetaZeroVal i)‖; linarith))
      linarith
  let T : ℝ := 2 / (r₂ - 1)
  have hT_sub_pos : 0 < r₂ - 1 := sub_pos.mpr hr₂_gt1
  have hT_pos : 0 < T := by positivity
  have hfin_T := Complex.finite_zetaZeroIdx_norm_le T
  let F₀ : Finset Complex.ZetaZeroIdx := F_max ∪ hfin_T.toFinset
  have hF_sub_F₀ : F_max ⊆ F₀ := Finset.subset_union_left
  let F_mid : Finset Complex.ZetaZeroIdx := F₀ \ F_max
  let S_inv : ℝ := ∑' i : Complex.ZetaZeroIdx, (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹
  have hS_inv_nn : 0 ≤ S_inv := tsum_nonneg fun _ ↦ by positivity
  let A₁ : ℝ := (F_max.card : ℝ) + (F_mid.card : ℝ)
  let A₂ : ℝ := (F_mid.card : ℝ) + 2 * S_inv
  let C_max : ℝ := (F_max.card : ℝ) / 2
  have hC_max_pos : 0 < C_max := div_pos (by exact_mod_cast hF_ne.card_pos) two_pos
  have hK_target_pos : 0 < C_max / (2 * max A₂ 1) :=
    div_pos hC_max_pos (mul_pos two_pos (lt_max_of_lt_right zero_lt_one))
  obtain ⟨N₀, _, hN₀_bd⟩ := exists_nat_mul_rpow_le (by linarith : 0 < r₂) hr₂_ltM hK_target_pos
  obtain ⟨N₂, hN₂_ge, hM_large⟩ := exists_pow_ge_linear hM1 hC_max_pos N₀ (A₁ - B + 1)
  let u : F_max → ℂ := fun i ↦ liZeroTransform (Complex.zetaZeroVal i.1) / (M : ℂ)
  have hu : ∀ i : F_max, ‖u i‖ = 1 := fun i ↦ by
    have heq : ‖liZeroTransform (Complex.zetaZeroVal i.1)‖ = M := (Finset.mem_filter.mp i.2).2
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), heq,
      div_self (by linarith)]
  obtain ⟨n, hn_ge, hre_ge⟩ := exists_unitCircle_simultaneous_re_ge_half u hu
    (by omega : 1 ≤ N₂)
  have hn1 : 1 ≤ n := by omega
  have hnN₀ : N₀ ≤ n := by omega
  refine ⟨n, hn1, ?_⟩
  let g_fin : Complex.ZetaZeroIdx → ℝ := fun i ↦ if i ∈ F₀ then liRealTerm n i else 0
  let g_tail : Complex.ZetaZeroIdx → ℝ := fun i ↦ if i ∈ F₀ then 0 else liRealTerm n i
  have hs_all := summable_liRealTerm n
  have hzero : ∀ i ∉ F₀, g_fin i = 0 := fun i hi ↦ by
    dsimp [g_fin]
    split_ifs
    rfl
  have hs_fin : Summable g_fin := summable_of_ne_finset_zero hzero
  have hs_tail : Summable g_tail :=
    hs_all.abs.of_norm_bounded fun i ↦ by
      rw [Real.norm_eq_abs]
      dsimp [g_tail]
      split_ifs
      · rw [abs_zero]; exact abs_nonneg _
      · exact le_rfl
  have hsplit_tsum : liCoeff n = (∑ i ∈ F₀, liRealTerm n i) + ∑' i : Complex.ZetaZeroIdx, g_tail i := by
    have hfun : liRealTerm n = fun i ↦ g_fin i + g_tail i := funext fun i ↦ by
      dsimp [g_fin, g_tail]; split_ifs <;> ring
    conv_lhs => rw [liCoeff, hfun]
    rw [hs_fin.tsum_add hs_tail, tsum_eq_sum hzero]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by
      dsimp [g_fin]; split_ifs; rfl
  have hsum_F₀ : ∑ i ∈ F₀, liRealTerm n i =
      (∑ i ∈ F_max, liRealTerm n i) + ∑ i ∈ F_mid, liRealTerm n i := by
    rw [← Finset.sum_sdiff hF_sub_F₀, add_comm]
  have hF_max_bd : ∑ i ∈ F_max, liRealTerm n i ≤ (F_max.card : ℝ) - C_max * M ^ n := by
    have hterm : ∀ i ∈ F_max, liRealTerm n i ≤ 1 - (1 / 2 : ℝ) * M ^ n := fun i hi ↦ by
      have hw_norm : ‖liZeroTransform (Complex.zetaZeroVal i)‖ = M := (Finset.mem_filter.mp hi).2
      have hw_eq : liZeroTransform (Complex.zetaZeroVal i) = (M : ℂ) * u ⟨i, hi⟩ := by
        dsimp [u]
        have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        field_simp [hMc]
      have hpow_re : ((liZeroTransform (Complex.zetaZeroVal i)) ^ n).re =
          M ^ n * (u ⟨i, hi⟩ ^ n).re := by
        rw [hw_eq, mul_pow, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      rw [liRealTerm, liComplexTerm, Complex.sub_re, Complex.one_re, hpow_re]
      have hre := hre_ge ⟨i, hi⟩
      nlinarith [pow_pos (by linarith : 0 < M) n]
    calc ∑ i ∈ F_max, liRealTerm n i
        ≤ ∑ _i ∈ F_max, (1 - (1 / 2 : ℝ) * M ^ n) := Finset.sum_le_sum hterm
      _ = (F_max.card : ℝ) * (1 - (1 / 2 : ℝ) * M ^ n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (F_max.card : ℝ) - C_max * M ^ n := by dsimp [C_max]; ring
  have hF_mid_bd : ∑ i ∈ F_mid, liRealTerm n i ≤ (F_mid.card : ℝ) * (1 + r₂ ^ n) := by
    have hterm : ∀ i ∈ F_mid, liRealTerm n i ≤ 1 + r₂ ^ n := fun i hi ↦ by
      have hnot : i ∉ F_max := (Finset.mem_sdiff.mp hi).2
      have hle : ‖liZeroTransform (Complex.zetaZeroVal i)‖ ≤ r₂ := hnonmax_le i hnot
      rw [liRealTerm, liComplexTerm, Complex.sub_re, Complex.one_re]
      have hbd : -((liZeroTransform (Complex.zetaZeroVal i)) ^ n).re ≤ r₂ ^ n := by
        calc -((liZeroTransform (Complex.zetaZeroVal i)) ^ n).re
            ≤ ‖(liZeroTransform (Complex.zetaZeroVal i)) ^ n‖ :=
              neg_le.mpr (abs_le.mp (Complex.abs_re_le_norm _)).1
          _ = ‖liZeroTransform (Complex.zetaZeroVal i)‖ ^ n := norm_pow _ _
          _ ≤ r₂ ^ n := pow_le_pow_left₀ (norm_nonneg _) hle n
      linarith
    calc ∑ i ∈ F_mid, liRealTerm n i
        ≤ ∑ _i ∈ F_mid, (1 + r₂ ^ n) := Finset.sum_le_sum hterm
      _ = (F_mid.card : ℝ) * (1 + r₂ ^ n) := by rw [Finset.sum_const, nsmul_eq_mul]
  have htail_bd : ∑' i : Complex.ZetaZeroIdx, g_tail i ≤
      2 * (n : ℝ) ^ 2 * r₂ ^ n * S_inv := by
    have hdom : Summable (fun i : Complex.ZetaZeroIdx ↦
        2 * (n : ℝ) ^ 2 * r₂ ^ n * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹) :=
      Complex.summable_zetaZeroVal_inv_norm_sq.mul_left _
    have hpt : ∀ i : Complex.ZetaZeroIdx, g_tail i ≤
        2 * (n : ℝ) ^ 2 * r₂ ^ n * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := fun i ↦ by
      dsimp [g_tail]
      split_ifs with hi
      · positivity
      · have hnot_T : T < ‖Complex.zetaZeroVal i‖ := by
          by_contra hle
          exact hi (Finset.mem_union_right _ (hfin_T.mem_toFinset.mpr
            (by change ‖Complex.zetaZeroVal i‖ ≤ T; linarith)))
        have hinv_le : 1 / ‖Complex.zetaZeroVal i‖ ≤ r₂ - 1 := by
          have h1 : 1 / ‖Complex.zetaZeroVal i‖ ≤ 1 / T :=
            one_div_le_one_div_of_le hT_pos hnot_T.le
          have h1T : 1 / T = (r₂ - 1) / 2 := by dsimp [T]; rw [one_div, inv_div]
          linarith [sub_pos.mpr hr₂_gt1]
        have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
        have hbin := abs_liRealTerm_binomial_bound hn1 (Complex.zetaZeroVal_ne_zero i)
          hstrip.1 hstrip.2.1
        have h1ρ : 1 + 1 / ‖Complex.zetaZeroVal i‖ ≤ r₂ := by linarith
        have hpow_r : (1 + 1 / ‖Complex.zetaZeroVal i‖) ^ (n - 2) ≤ r₂ ^ n := by
          calc (1 + 1 / ‖Complex.zetaZeroVal i‖) ^ (n - 2)
              ≤ r₂ ^ (n - 2) := pow_le_pow_left₀ (by positivity) h1ρ _
            _ ≤ r₂ ^ n := pow_le_pow_right₀ (by linarith) (Nat.sub_le n 2)
        have hr_ge1 : 1 ≤ r₂ ^ n := one_le_pow₀ (by linarith)
        have hn_le_n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          nlinarith
        calc liRealTerm n i ≤ |liRealTerm n i| := le_abs_self _
          _ ≤ ((n : ℝ) + (n : ℝ) ^ 2 * (1 + 1 / ‖Complex.zetaZeroVal i‖) ^ (n - 2)) /
                ‖Complex.zetaZeroVal i‖ ^ 2 := hbin
          _ ≤ ((n : ℝ) ^ 2 * r₂ ^ n + (n : ℝ) ^ 2 * r₂ ^ n) / ‖Complex.zetaZeroVal i‖ ^ 2 := by
              refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) (sq_nonneg _)
              · have hmul_le : (n : ℝ) * 1 ≤ (n : ℝ) ^ 2 * r₂ ^ n :=
                  mul_le_mul hn_le_n2 hr_ge1 zero_le_one (sq_nonneg _)
                linarith
              · exact mul_le_mul_of_nonneg_left hpow_r (sq_nonneg _)
          _ = 2 * (n : ℝ) ^ 2 * r₂ ^ n * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := by ring
    calc ∑' i : Complex.ZetaZeroIdx, g_tail i
        ≤ ∑' i : Complex.ZetaZeroIdx,
            2 * (n : ℝ) ^ 2 * r₂ ^ n * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ :=
          hs_tail.tsum_le_tsum hpt hdom
      _ = 2 * (n : ℝ) ^ 2 * r₂ ^ n * S_inv := tsum_mul_left
  have h1_le_n2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith
  have hA2_bd : (F_mid.card : ℝ) * r₂ ^ n + 2 * (n : ℝ) ^ 2 * r₂ ^ n * S_inv ≤
      (C_max / 2) * M ^ n := by
    have hM_pos : 0 < M ^ n := pow_pos (by linarith) n
    have hsub1 : (F_mid.card : ℝ) * r₂ ^ n + 2 * (n : ℝ) ^ 2 * r₂ ^ n * S_inv ≤
        A₂ * ((n : ℝ) ^ 2 * r₂ ^ n) := by
      have hr2n : 0 ≤ r₂ ^ n := pow_nonneg hr₂_pos.le n
      have hmid1 : (F_mid.card : ℝ) * r₂ ^ n ≤ (F_mid.card : ℝ) * ((n : ℝ) ^ 2 * r₂ ^ n) := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le_n2 hr2n) (Nat.cast_nonneg _)
      calc (F_mid.card : ℝ) * r₂ ^ n + 2 * (n : ℝ) ^ 2 * r₂ ^ n * S_inv
          ≤ (F_mid.card : ℝ) * ((n : ℝ) ^ 2 * r₂ ^ n) +
              2 * S_inv * ((n : ℝ) ^ 2 * r₂ ^ n) := by linarith
        _ = A₂ * ((n : ℝ) ^ 2 * r₂ ^ n) := by dsimp [A₂]; ring
    have hsub2 : A₂ * ((n : ℝ) ^ 2 * r₂ ^ n) ≤ max A₂ 1 * ((n : ℝ) ^ 2 * (r₂ / M) ^ n) * M ^ n := by
      have hrm : (r₂ / M) ^ n * M ^ n = r₂ ^ n := by
        conv_lhs => rw [div_pow, div_mul_cancel₀ _ hM_pos.ne']
      have heq : (n : ℝ) ^ 2 * r₂ ^ n = ((n : ℝ) ^ 2 * (r₂ / M) ^ n) * M ^ n := by
        rw [mul_assoc, hrm]
      rw [heq]
      have hnn : 0 ≤ (n : ℝ) ^ 2 * (r₂ / M) ^ n * M ^ n :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (div_nonneg hr₂_pos.le (by linarith)) _))
          hM_pos.le
      calc A₂ * ((n : ℝ) ^ 2 * (r₂ / M) ^ n * M ^ n)
          ≤ max A₂ 1 * ((n : ℝ) ^ 2 * (r₂ / M) ^ n * M ^ n) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
        _ = max A₂ 1 * ((n : ℝ) ^ 2 * (r₂ / M) ^ n) * M ^ n := by ring
    have hsub3 : max A₂ 1 * ((n : ℝ) ^ 2 * (r₂ / M) ^ n) ≤ C_max / 2 := by
      have := mul_le_mul_of_nonneg_left (hN₀_bd n hnN₀) (le_trans zero_le_one (le_max_right A₂ 1))
      have hmax1 : 0 < max A₂ 1 := lt_max_of_lt_right zero_lt_one
      have hmax_pos : (max A₂ 1 : ℝ) ≠ 0 := hmax1.ne'
      calc max A₂ 1 * ((n : ℝ) ^ 2 * (r₂ / M) ^ n)
          ≤ max A₂ 1 * (C_max / (2 * max A₂ 1)) := this
        _ = C_max / 2 := by
            rw [← mul_div_assoc, mul_comm (2 : ℝ) (max A₂ 1), mul_div_mul_left _ _ hmax_pos]
    exact hsub1.trans (hsub2.trans (mul_le_mul_of_nonneg_right hsub3 hM_pos.le))
  calc liCoeff n
      = (∑ i ∈ F_max, liRealTerm n i) + (∑ i ∈ F_mid, liRealTerm n i) +
          ∑' i : Complex.ZetaZeroIdx, g_tail i := by rw [hsplit_tsum, hsum_F₀]
    _ ≤ ((F_max.card : ℝ) - C_max * M ^ n) + (F_mid.card : ℝ) * (1 + r₂ ^ n) +
          2 * (n : ℝ) ^ 2 * r₂ ^ n * S_inv :=
        add_le_add (add_le_add hF_max_bd hF_mid_bd) htail_bd
    _ = A₁ + ((F_mid.card : ℝ) * r₂ ^ n + 2 * (n : ℝ) ^ 2 * r₂ ^ n * S_inv) - C_max * M ^ n := by
        dsimp [A₁]; ring
    _ ≤ A₁ + (C_max / 2) * M ^ n - C_max * M ^ n :=
        sub_le_sub (add_le_add le_rfl hA2_bd) le_rfl
    _ = A₁ - (C_max / 2) * M ^ n := by ring
    _ < B := by linarith [hM_large n hn_ge]

theorem riemannHypothesis_iff_forall_liCoeff_nonneg :
    RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeff n := by
  refine ⟨fun hRH n hn ↦ liCoeff_nonneg_of_rh hRH n, fun h ↦ ?_⟩
  by_contra hNRH
  obtain ⟨n, hn, hlt⟩ := exists_liCoeff_lt_of_not_rh hNRH 0
  linarith [h n hn]

theorem riemannHypothesis_iff_forall_liCoeff_pos :
    RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → 0 < liCoeff n := by
  refine ⟨fun hRH _ hn ↦ liCoeff_pos_of_rh hRH hn, fun h ↦ ?_⟩
  exact riemannHypothesis_iff_forall_liCoeff_nonneg.mpr fun n hn ↦ (h n hn).le

theorem riemannHypothesis_iff_bddBelow_liCoeff :
    RiemannHypothesis ↔ BddBelow (Set.range fun n : ℕ ↦ liCoeff n) := by
  refine ⟨fun hRH ↦ ⟨0, ?_⟩, fun hbdd ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact liCoeff_nonneg_of_rh hRH n
  · by_contra hNRH
    obtain ⟨B, hB⟩ := hbdd
    obtain ⟨n, _, hlt⟩ := exists_liCoeff_lt_of_not_rh hNRH B
    exact absurd (hB ⟨n, rfl⟩) (not_le_of_gt hlt)

end MathPapers.MertensFareyLi

