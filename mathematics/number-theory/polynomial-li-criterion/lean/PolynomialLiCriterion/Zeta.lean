-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, The Mertens Function, Farey Discrepancies, and Li's Criterion
-- (2026), §4, doi:10.5281/zenodo.25693988. The public source revision is 4db1a807.
module

public import PolynomialLiCriterion.Multiset
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSum
public import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# The Li normalization for the Riemann zeta function

The inverse-square sum gives admissibility. Unbounded zero ordinates rule
out a finite set of roots of unity and yield strict positivity under RH.
-/

open Filter Topology
public section
namespace MathPapers.MertensFareyLi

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

/-- Admissibility uses the strip and the inverse-square zero sum only. -/
theorem zeta_admissible :
    PolynomialLi.Admissible (fun i ↦ liZeroTransform (Complex.zetaZeroVal i)) := by
  have hs := Complex.summable_zetaZeroVal_inv_norm_sq
  constructor
  · refine hs.of_norm_bounded fun i ↦ ?_
    have h := Complex.zetaZeroVal_mem_criticalStrip i
    change ‖|(1 - liZeroTransform (Complex.zetaZeroVal i)).re|‖ ≤ (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹
    rw [liZeroTransform, sub_sub_cancel, one_div, Complex.inv_re, Real.norm_eq_abs, abs_abs,
      Complex.normSq_eq_norm_sq, abs_div, abs_of_pos h.1,
      abs_of_nonneg (sq_nonneg _), ← one_div]
    exact div_le_div_of_nonneg_right h.2.1.le (sq_nonneg _)
  · simpa only [liZeroTransform, sub_sub_cancel, one_div, norm_inv, inv_pow] using hs

theorem summable_liRealTerm (n : ℕ) : Summable (liRealTerm n) :=
  zeta_admissible.summable n

theorem liCoeff_zero : liCoeff 0 = 0 := by
  simp [liCoeff, liRealTerm, liComplexTerm]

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
  let S := Polynomial.nthRootsFinset n (1 : ℂ)
  let height (z : ℂ) : ℝ := ((1 - z)⁻¹).im
  obtain ⟨B,hB⟩ := (S.finite_toSet.image height).bddAbove
  obtain ⟨k,hk⟩ := (Complex.tendsto_zetaZeroPosOrd_atTop.eventually (eventually_gt_atTop B)).exists
  let i := (Complex.upperHalfZetaZeroEquivNat k).1
  let w := liZeroTransform (Complex.zetaZeroVal i)
  have hw : w ^ n ≠ 1 := by
    intro he
    have hu : height w ≤ B := hB ⟨w,(Polynomial.mem_nthRootsFinset hn _).mpr he,rfl⟩
    have hh : height w = Complex.zetaZeroPosOrd k := by
      unfold height w
      rw [liZeroTransform, sub_sub_cancel, one_div, inv_inv]
      rfl
    exact hk.not_ge (hh ▸ hu)
  have hp : 0 < liRealTerm n i := by
    refine lt_of_le_of_ne (hnonneg i) ?_
    intro he
    apply hw
    have hre : (w ^ n).re = 1 := by
      change 0 = (1 - w ^ n).re at he
      rw [Complex.sub_re, Complex.one_re] at he
      linarith
    have hunit : ‖w‖ = 1 :=
      (norm_liZeroTransform_eq_one_iff (Complex.zetaZeroVal_ne_zero i)).mpr
        (Complex.zetaZeroVal_re_eq_half_of_rh hRH i)
    have hsq := Complex.normSq_eq_norm_sq (w ^ n)
    rw [Complex.normSq_apply, hre, norm_pow, hunit, one_pow] at hsq
    exact Complex.ext hre (by rw [Complex.one_im]; nlinarith)
  exact (summable_liRealTerm n).tsum_pos hnonneg i hp

theorem liCoeff_nonneg_of_rh (hRH : RiemannHypothesis) (n : ℕ) :
    0 ≤ liCoeff n := by
  cases n with
  | zero => rw [liCoeff_zero]
  | succ m => exact (liCoeff_pos_of_rh hRH (Nat.succ_pos m)).le

end MathPapers.MertensFareyLi
