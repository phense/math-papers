-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, The Mertens Function, Farey Discrepancies, and Li's Criterion
-- (2026), §4, doi:10.5281/zenodo.25693988. The public source revision is 4db1a807.
module

public import PolynomialLiCriterion.Zeta
import Mathlib.Tactic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Independent check of the coefficient convention

Reflection pairs the logarithmic derivatives before any power-series
interchange. The coefficient of order n is the Li sum at index n+1.
-/

open Filter MeasureTheory Real Set Topology
open scoped BigOperators ComplexConjugate

public section
namespace MathPapers.MertensFareyLi

/-! ### Keiper–Li Generating Function and Iterated Derivatives -/

private lemma exists_norm_liZeroTransform_le :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ i : Complex.ZetaZeroIdx, ‖liZeroTransform (Complex.zetaZeroVal i)‖ ≤ R := by
  let f (i : Complex.ZetaZeroIdx) := ‖liZeroTransform (Complex.zetaZeroVal i)‖
  have hf : {i | 2 ≤ f i}.Finite := zeta_admissible.finite_above (by norm_num)
  obtain ⟨B,hB⟩ := (hf.image f).bddAbove
  refine ⟨max 2 B, le_max_left _ _, fun i ↦ ?_⟩
  rcases le_total (f i) 2 with hi|hi
  · exact hi.trans (le_max_left _ _)
  · exact (hB ⟨i,hi,rfl⟩).trans (le_max_right _ _)

private noncomputable def pairLiTerm (n : ℕ) (i : Complex.ZetaZeroIdx) : ℂ :=
  (1 / 2 : ℂ) * (liComplexTerm (n + 1) (Complex.zetaZeroVal i) +
    liComplexTerm (n + 1) (1 - Complex.zetaZeroVal i))

/-- The reciprocal product removes the first-order term before summation. -/
private lemma pairLiTerm_norm_le (R : ℝ) (hR : 2 ≤ R)
    (hR_bd : ∀ i : Complex.ZetaZeroIdx, ‖liZeroTransform (Complex.zetaZeroVal i)‖ ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ i : Complex.ZetaZeroIdx,
      ‖pairLiTerm n i‖ ≤ C * (R ^ 2) ^ n * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := by
  have hr : 1 < R := by linarith
  have hd := sub_pos.mpr hr
  have hp := zero_lt_one.trans hr
  refine ⟨R^3 / (2 * (R - 1)^2),by positivity,fun n i ↦ ?_⟩
  let ρ := Complex.zetaZeroVal i
  let w := liZeroTransform ρ
  have hρ0 := Complex.zetaZeroVal_ne_zero i
  have hρ1 : ρ ≠ 1 := fun h ↦ by
    have hu : ρ.re < 1 := (Complex.zetaZeroVal_mem_criticalStrip i).2.1
    rw [h, Complex.one_re] at hu
    exact lt_irrefl _ hu
  have hw : w ≠ 0 := liZeroTransform_ne_zero hρ1
  have hi : ‖w⁻¹‖ ≤ R := by
    have ht := hR_bd (Complex.zetaZeroOneSub i)
    rw [Complex.zetaZeroVal_zetaZeroOneSub, liZeroTransform_one_sub hρ0 hρ1] at ht
    exact ht
  have he : pairLiTerm n i = (1/2 : ℂ) * ((1-w^(n+1)) * (1-(w⁻¹)^(n+1))) := by
    rw [pairLiTerm, liComplexTerm, liComplexTerm, liZeroTransform_one_sub hρ0 hρ1]
    change (1/2 : ℂ) * ((1-w^(n+1)) + (1-(w⁻¹)^(n+1))) = _
    have ht : w^(n+1) * (w⁻¹)^(n+1) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw, one_pow]
    linear_combination -ht / 2
  have hb : ‖1-w⁻¹‖ ≤ R * ‖1-w‖ := by
    rw [show 1-w⁻¹ = w⁻¹ * (w-1) by rw [mul_sub, inv_mul_cancel₀ hw, mul_one],
      norm_mul, norm_sub_rev w]
    exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)
  have heq : ‖1-w‖ = ‖ρ‖⁻¹ := by
    rw [show w = 1 - 1 / ρ from rfl, sub_sub_cancel, one_div, norm_inv]
  rw [he, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  calc
    _ ≤ 1 / 2 * ((R^(n+1) / (R-1) * ‖1-w‖) *
        (R^(n+1) / (R-1) * (R * ‖1-w‖))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul (PolynomialLi.geom_bound hr (hR_bd i) _)
        ((PolynomialLi.geom_bound hr hi _).trans (mul_le_mul_of_nonneg_left hb (by positivity)))
        (norm_nonneg _) (by positivity)) (by norm_num)
    _ = _ := by
      rw [heq, pow_succ, ← pow_mul, mul_comm 2 n, pow_mul]
      change _ = _ * (‖ρ‖ ^ 2)⁻¹
      rw [div_eq_mul_inv (R^3), mul_inv, ← inv_pow (R - 1)]
      ring

private lemma summable_pairLiTerm (n : ℕ) : Summable (pairLiTerm n) := by
  obtain ⟨R, hR, hR_bd⟩ := exists_norm_liZeroTransform_le
  obtain ⟨C, _, hbd⟩ := pairLiTerm_norm_le R hR hR_bd
  exact (Complex.summable_zetaZeroVal_inv_norm_sq.mul_left (C * (R ^ 2) ^ n)).of_norm_bounded
    (hbd n)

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
  obtain ⟨B,hB,hB_bd⟩ := exists_norm_liZeroTransform_le
  obtain ⟨C,_,hpair_bd⟩ := pairLiTerm_norm_le B hB hB_bd
  let R := B^2
  have hb : B ≤ R := by unfold R; nlinarith
  have hR : 2 ≤ R := hB.trans hb
  have hR_bd (i : Complex.ZetaZeroIdx) : ‖liZeroTransform (Complex.zetaZeroVal i)‖ ≤ R :=
    (hB_bd i).trans hb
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

end MathPapers.MertensFareyLi
