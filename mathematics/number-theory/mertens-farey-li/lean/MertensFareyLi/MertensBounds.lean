module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import PaperLib.NumberTheory.ArithmeticFunction.Mertens.Basic
public import PaperLib.NumberTheory.MoebiusAsymptotics.Basic
public import TauCeti.NumberTheory.LSeries.Convergence

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import PaperLib.NumberTheory.ArithmeticFunction.HyperbolaMethod
import PaperLib.NumberTheory.ArithmeticFunction.Mertens.ZetaZeros
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSum
import PaperLib.NumberTheory.Farey.TotientAsymptotics
import PaperLib.NumberTheory.LSeries.Cahen
import PaperLib.NumberTheory.MoebiusAsymptotics.LittlewoodRH

/-!
# Mertens Bounds, Möbius Convergence Abscissa, and Squarefree Asymptotics under RH

Building on Littlewood's equivalence for `PaperLib.ArithmeticFunction.mertens`, this module
establishes:

1. **Abel-summation equivalence for reciprocal Möbius partial sums**: `moebiusRecipPartialSum N =
   ∑_{n=1}^N μ(n)/n` satisfies `|moebiusRecipPartialSum N| = O_ε(N^{-1/2 + ε})` for all `ε > 0`
   if and only if `RiemannHypothesis` holds.
2. **Exact ordinary convergence abscissa of `L(μ, s)`**: unconditionally `1 / 2 ≤ abscissaOfConv μ`,
   with equality `abscissaOfConv μ = 1 / 2` (and ordinary convergence of `∑ μ(n)/n^s` for all
   `Re(s) > 1 / 2`) equivalent to `RiemannHypothesis`.
3. **Squarefree counting function `Q(x)`**: exact identity `Q(x) = ∑_{d=1}^{⌊√x⌋} μ(d) ⌊x/d²⌋`,
   unconditional bound `|Q(x) - (6/π²) x| ≤ 3 √x`, and the conditional Axer / Dirichlet-hyperbola
   improvement `Q(x) - (6/π²) x = O_ε(x^{2/5 + ε})` under `RiemannHypothesis`.

Every theorem in this file uses strictly standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Complex Filter Finset Real
open scoped Asymptotics ArithmeticFunction ArithmeticFunction.Moebius LSeries.notation Topology
open PaperLib.ArithmeticFunction

namespace MathPapers.MertensFareyLi

/-! ### 1. Finite Abel Summation Helpers and Telescoping Bounds -/

/-- Exact discrete Abel summation identity on `Finset.Icc 1 N`. -/
theorem abel_sum_Icc (a w : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, a n * w n =
      (∑ n ∈ Finset.Icc 1 N, a n) * w N +
        ∑ n ∈ Finset.Ico 1 N, (∑ k ∈ Finset.Icc 1 n, a k) * (w n - w (n + 1)) := by
  cases N with
  | zero => simp
  | succ m =>
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos (m + 1)), ih,
        Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le m)),
        Finset.sum_Icc_succ_top (Nat.succ_pos (m + 1))]
      ring

/-- Exact discrete Abel summation identity on half-open integer intervals `Finset.Ioc A B`
(`A ≤ B`). -/
theorem abel_sum_Ioc (a w : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ n ∈ Finset.Ioc A B, a n * w n =
      (∑ k ∈ Finset.Icc 1 B, a k) * w B - (∑ k ∈ Finset.Icc 1 A, a k) * w A +
        ∑ n ∈ Finset.Ico A B, (∑ k ∈ Finset.Icc 1 n, a k) * (w n - w (n + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hAB
  induction m with
  | zero => simp
  | succ m ih =>
    have hAm : A ≤ A + m := Nat.le_add_right A m
    rw [show A + (m + 1) = (A + m).succ by omega, Finset.sum_Ioc_succ_top hAm,
      show (A + m).succ = A + m + 1 by omega,
      ih hAm, Finset.sum_Ico_succ_top hAm,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ A + m + 1)]
    ring

private lemma rpow_sub_succ_inv_pos_telescope {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (n : ℝ) ^ θ * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) ≤
      (2 / (1 - θ)) * ((n : ℝ) ^ (θ - 1) - ((n + 1 : ℕ) : ℝ) ^ (θ - 1)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (θ - 1)) (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
    fun t ht ↦ (Real.continuousAt_rpow_const t (θ - 1)
      (Or.inl (hn_pos.trans_le ht.1).ne')).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt (fun x : ℝ ↦ x ^ (θ - 1)) ((θ - 1) * t ^ (θ - 2)) t := fun t ht ↦ by
    have ht_pos : 0 < t := hn_pos.trans ht.1
    simpa only [show θ - 1 - 1 = θ - 2 by ring] using
      Real.hasDerivAt_rpow_const (p := θ - 1) (Or.inl ht_pos.ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (θ - 1)) _ hlt hcont hderiv
  have hc_pos : 0 < c := hn_pos.trans hc.1
  have hc_le : c ≤ ((n + 1 : ℕ) : ℝ) := hc.2.le
  have hsub1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
  rw [hsub1, div_one] at hslope
  have hdiff_rpow : (n : ℝ) ^ (θ - 1) - ((n + 1 : ℕ) : ℝ) ^ (θ - 1) =
      (1 - θ) * c ^ (θ - 2) := by
    linarith
  have hge_c : ((n + 1 : ℕ) : ℝ) ^ (θ - 2) ≤ c ^ (θ - 2) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc_le (by linarith)
  have hinv_eq : (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ = ((n : ℝ) * ((n + 1 : ℕ) : ℝ))⁻¹ := by
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [inv_sub_inv hn_pos.ne' hn1_pos.ne', hsub1, one_div]
  have hn_le_n1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast; linarith
  have hratio_pow : (n : ℝ) ^ (θ - 1) ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ (θ - 1) := by
    have h2 : ((n + 1 : ℕ) : ℝ) ^ (1 - θ) ≤ (2 * (n : ℝ)) ^ (1 - θ) :=
      Real.rpow_le_rpow (by positivity) hn_le_n1 (by linarith)
    have h2_le : (2 : ℝ) ^ (1 - θ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2)
    rw [Real.mul_rpow zero_le_two hn_pos.le] at h2
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hn_pos.le (θ - 1))
    rw [mul_assoc, ← Real.rpow_add hn_pos, show (1 - θ) + (θ - 1) = 0 by ring,
      Real.rpow_zero, mul_one] at hmul
    have hmul' := mul_le_mul_of_nonneg_right hmul
      (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) (θ - 1))
    rw [mul_right_comm, ← Real.rpow_add (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)),
      show (1 - θ) + (θ - 1) = 0 by ring, Real.rpow_zero, one_mul] at hmul'
    exact hmul'.trans (mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg (by positivity) _))
  have hlhs_eq : (n : ℝ) ^ θ * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) =
      (n : ℝ) ^ (θ - 1) * ((n + 1 : ℕ) : ℝ)⁻¹ := by
    rw [hinv_eq, show θ - 1 = θ + (-1) by ring, Real.rpow_add hn_pos, Real.rpow_neg_one,
      mul_inv, mul_assoc]
  have hrhs_eq : ((n + 1 : ℕ) : ℝ) ^ (θ - 1) * ((n + 1 : ℕ) : ℝ)⁻¹ =
      ((n + 1 : ℕ) : ℝ) ^ (θ - 2) := by
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [← Real.rpow_neg_one, ← Real.rpow_add hn1_pos]
    congr 1; ring
  calc (n : ℝ) ^ θ * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)
      = (n : ℝ) ^ (θ - 1) * ((n + 1 : ℕ) : ℝ)⁻¹ := hlhs_eq
    _ ≤ (2 * ((n + 1 : ℕ) : ℝ) ^ (θ - 1)) * ((n + 1 : ℕ) : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hratio_pow (by positivity)
    _ = 2 * ((n + 1 : ℕ) : ℝ) ^ (θ - 2) := by rw [mul_assoc, hrhs_eq]
    _ ≤ 2 * c ^ (θ - 2) := mul_le_mul_of_nonneg_left hge_c zero_le_two
    _ = (2 / (1 - θ)) * ((n : ℝ) ^ (θ - 1) - ((n + 1 : ℕ) : ℝ) ^ (θ - 1)) := by
        rw [hdiff_rpow]; field_simp [show (1 - θ) ≠ 0 by linarith]

private lemma sum_Ico_rpow_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (N : ℕ) :
    ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (α - 1) ≤ (N : ℝ) ^ α / α := by
  cases N with
  | zero => simp; positivity
  | succ m =>
    have hstep : ∀ n ∈ Finset.Ico 1 (m + 1),
        (n : ℝ) ^ (α - 1) ≤ ((n : ℝ) ^ α - ((n - 1 : ℕ) : ℝ) ^ α) / α := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      rcases eq_or_lt_of_le hn1 with rfl | hgt
      · simp only [Nat.cast_one, Real.one_rpow, Nat.sub_self, Nat.cast_zero,
          Real.zero_rpow hα0.ne', sub_zero]
        exact (le_div_iff₀ hα0).mpr (by simpa using hα1)
      · have hn_pred : 1 ≤ n - 1 := by omega
        have hpred_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn_pred
        have hlt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by
          have : n - 1 < n := by omega
          exact_mod_cast this
        have hcont : ContinuousOn (fun t : ℝ ↦ t ^ α) (Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) :=
          fun t ht ↦ (Real.continuousAt_rpow_const t α
            (Or.inl (hpred_pos.trans_le ht.1).ne')).continuousWithinAt
        have hderiv : ∀ t ∈ Set.Ioo ((n - 1 : ℕ) : ℝ) (n : ℝ),
            HasDerivAt (fun x : ℝ ↦ x ^ α) (α * t ^ (α - 1)) t := fun t ht ↦
          Real.hasDerivAt_rpow_const (Or.inl (hpred_pos.trans ht.1).ne')
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ α) _ hlt hcont hderiv
        have hsub1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
          rw [Nat.cast_sub hn1]; ring
        rw [hsub1, div_one] at hslope
        have hdiff : (n : ℝ) ^ α - ((n - 1 : ℕ) : ℝ) ^ α = α * c ^ (α - 1) := hslope.symm
        have hc_pos : 0 < c := hpred_pos.trans hc.1
        have hle_c : (n : ℝ) ^ (α - 1) ≤ c ^ (α - 1) :=
          Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
        rw [hdiff, mul_div_cancel_left₀ _ hα0.ne']
        exact hle_c
    calc ∑ n ∈ Finset.Ico 1 (m + 1), (n : ℝ) ^ (α - 1)
        ≤ ∑ n ∈ Finset.Ico 1 (m + 1), ((n : ℝ) ^ α - ((n - 1 : ℕ) : ℝ) ^ α) / α :=
          Finset.sum_le_sum hstep
      _ = (∑ n ∈ Finset.Ico 1 (m + 1), ((n : ℝ) ^ α - ((n - 1 : ℕ) : ℝ) ^ α)) / α := by
          rw [← Finset.sum_div]
      _ = ((m : ℝ) ^ α - ((0 : ℕ) : ℝ) ^ α) / α := by
          congr 1
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_right]
          have hshift : ∑ k ∈ Finset.range m, (((1 + k : ℕ) : ℝ) ^ α - (((1 + k) - 1 : ℕ) : ℝ) ^ α) =
              ∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ) ^ α - (k : ℝ) ^ α) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [show 1 + k = k + 1 by omega, Nat.add_sub_cancel]
          rw [hshift, Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ α)]
      _ ≤ ((m + 1 : ℕ) : ℝ) ^ α / α := by
          rw [Nat.cast_zero, Real.zero_rpow hα0.ne', sub_zero]
          exact div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (Nat.cast_nonneg m) (by push_cast; linarith) hα0.le) hα0.le

/-! ### 2. Reciprocal Möbius Partial Sums and Littlewood Equivalence -/

/-- **Forward Abel summation transfer**: if `|mertens x| ≤ C * x ^ θ` for all `x ≥ 1` with
`0 < θ < 1`, then `|moebiusRecipPartialSum N| ≤ C * (1 + 2 / (1 - θ)) * N ^ (θ - 1)` for all
`N ≥ 1`. -/
theorem abs_moebiusRecipPartialSum_le_of_abs_mertens_le {C θ : ℝ} (hC : 0 ≤ C)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hM : ∀ x : ℝ, 1 ≤ x → |mertens x| ≤ C * x ^ θ) {N : ℕ} (hN : 1 ≤ N) :
    |ArithmeticFunction.moebiusRecipPartialSum N| ≤
      C * (1 + 2 / (1 - θ)) * (N : ℝ) ^ (θ - 1) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  let S : ℕ → ℝ := fun M ↦ ArithmeticFunction.moebiusRecipPartialSum M
  let F : ℕ → ℝ := fun M ↦
    S M - mertens M * (M : ℝ)⁻¹ -
      ∑ n ∈ Finset.Ico N M, mertens n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)
  have hF_const : ∀ M : ℕ, N ≤ M → F M = S N - mertens N * (N : ℝ)⁻¹ := by
    intro M hNM
    have hdiff : S M - S N = ∑ n ∈ Finset.Ioc N M, (μ n : ℝ) * (n : ℝ)⁻¹ := by
      simp only [S, ArithmeticFunction.moebiusRecipPartialSum_def, div_eq_mul_inv]
      have hsub : Finset.Icc 1 M = Finset.Icc 1 N ∪ Finset.Ioc N M := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Ioc N M) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      rw [hsub, Finset.sum_union hdisj, add_sub_cancel_left]
    have habel := abel_sum_Ioc (fun n ↦ (μ n : ℝ)) (fun n ↦ (n : ℝ)⁻¹) hNM
    have hM_cast : ∀ k : ℕ, ∑ j ∈ Finset.Icc 1 k, (μ j : ℝ) = mertens (k : ℝ) := fun k ↦ by
      rw [mertens_natCast, mertensNat_def]; push_cast; rfl
    simp_rw [hM_cast] at habel
    rw [habel] at hdiff
    dsimp only [F]
    calc S M - mertens M * (M : ℝ)⁻¹ -
          ∑ n ∈ Finset.Ico N M, mertens n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)
        = (S M - S N) + S N - mertens M * (M : ℝ)⁻¹ -
          ∑ n ∈ Finset.Ico N M, mertens n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by ring
      _ = S N - mertens N * (N : ℝ)⁻¹ := by rw [hdiff]; ring
  have htend_zero : Tendsto (fun M : ℕ ↦ S M - mertens M * (M : ℝ)⁻¹) atTop (𝓝 0) := by
    have hS0 : Tendsto S atTop (𝓝 0) := ArithmeticFunction.tendsto_moebiusRecipPartialSum
    have hM0 : Tendsto (fun M : ℕ ↦ mertens M * (M : ℝ)⁻¹) atTop (𝓝 0) := by
      have hlim : Tendsto (fun M : ℕ ↦ C * (M : ℝ) ^ (-(1 - θ))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using
          (((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - θ)).comp
            tendsto_natCast_atTop_atTop).const_mul C)
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM1
      have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hM_pos.le)]
      calc |mertens M| * (M : ℝ)⁻¹ ≤ (C * (M : ℝ) ^ θ) * (M : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (hM (M : ℝ) (by exact_mod_cast hM1)) (by positivity)
        _ = C * ((M : ℝ) ^ θ * (M : ℝ) ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
        _ = C * (M : ℝ) ^ (-(1 - θ)) := by
            rw [← Real.rpow_add hM_pos]; congr 2; ring
    simpa using hS0.sub hM0
  have hbound : ∀ M : ℕ, N ≤ M →
      |S N - mertens N * (N : ℝ)⁻¹ - (S M - mertens M * (M : ℝ)⁻¹)| ≤
        C * (2 / (1 - θ)) * (N : ℝ) ^ (θ - 1) := by
    intro M hNM
    have hsum_eq : S N - mertens N * (N : ℝ)⁻¹ - (S M - mertens M * (M : ℝ)⁻¹) =
        -∑ n ∈ Finset.Ico N M, mertens n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
      have := hF_const M hNM
      dsimp only [F] at this
      linarith
    rw [hsum_eq, abs_neg]
    calc |∑ n ∈ Finset.Ico N M, mertens n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)|
        ≤ ∑ n ∈ Finset.Ico N M, |mertens n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ico N M,
            C * (2 / (1 - θ)) * ((n : ℝ) ^ (θ - 1) - ((n + 1 : ℕ) : ℝ) ^ (θ - 1)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hnN : N ≤ n := (Finset.mem_Ico.mp hn).1
          have hn1 : 1 ≤ n := hN.trans hnN
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
          have hsub_nn : 0 ≤ (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ := by
            rw [sub_nonneg]
            exact inv_anti₀ hn_pos (by push_cast; linarith)
          rw [abs_mul, abs_of_nonneg hsub_nn]
          calc |mertens n| * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)
              ≤ (C * (n : ℝ) ^ θ) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) :=
                mul_le_mul_of_nonneg_right (hM (n : ℝ) (by exact_mod_cast hn1)) hsub_nn
            _ = C * ((n : ℝ) ^ θ * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)) := by ring
            _ ≤ C * ((2 / (1 - θ)) * ((n : ℝ) ^ (θ - 1) - ((n + 1 : ℕ) : ℝ) ^ (θ - 1))) :=
                mul_le_mul_of_nonneg_left (rpow_sub_succ_inv_pos_telescope hn1 hθ0 hθ1) hC
            _ = C * (2 / (1 - θ)) * ((n : ℝ) ^ (θ - 1) - ((n + 1 : ℕ) : ℝ) ^ (θ - 1)) := by ring
      _ = C * (2 / (1 - θ)) * ((N : ℝ) ^ (θ - 1) - (M : ℝ) ^ (θ - 1)) := by
          rw [← Finset.mul_sum]
          congr 1
          simpa only [neg_sub_neg] using
            Finset.sum_Ico_sub (fun n : ℕ ↦ -(n : ℝ) ^ (θ - 1)) hNM
      _ ≤ C * (2 / (1 - θ)) * (N : ℝ) ^ (θ - 1) := by
          have hM_nn : 0 ≤ (M : ℝ) ^ (θ - 1) := Real.rpow_nonneg (Nat.cast_nonneg M) _
          have hcoeff : 0 ≤ C * (2 / (1 - θ)) := by
            exact mul_nonneg hC (div_nonneg zero_le_two (by linarith))
          nlinarith
  have hmain_lim : Tendsto (fun M : ℕ ↦ |S N - mertens N * (N : ℝ)⁻¹ - (S M - mertens M * (M : ℝ)⁻¹)|)
      atTop (𝓝 |S N - mertens N * (N : ℝ)⁻¹|) := by
    have hsub : Tendsto (fun M : ℕ ↦ S N - mertens N * (N : ℝ)⁻¹ - (S M - mertens M * (M : ℝ)⁻¹))
        atTop (𝓝 (S N - mertens N * (N : ℝ)⁻¹ - 0)) := tendsto_const_nhds.sub htend_zero
    rw [sub_zero] at hsub
    exact hsub.abs
  have htail_le : |S N - mertens N * (N : ℝ)⁻¹| ≤ C * (2 / (1 - θ)) * (N : ℝ) ^ (θ - 1) :=
    le_of_tendsto hmain_lim (eventually_atTop.mpr ⟨N, hbound⟩)
  have hbdry_le : |mertens N * (N : ℝ)⁻¹| ≤ C * (N : ℝ) ^ (θ - 1) := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    calc |mertens N| * (N : ℝ)⁻¹ ≤ (C * (N : ℝ) ^ θ) * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (hM (N : ℝ) (by exact_mod_cast hN)) (by positivity)
      _ = C * ((N : ℝ) ^ θ * (N : ℝ) ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
      _ = C * (N : ℝ) ^ (θ - 1) := by rw [← Real.rpow_add hN_pos]; congr 1
  have hSN_split : |S N| ≤ |S N - mertens N * (N : ℝ)⁻¹| + |mertens N * (N : ℝ)⁻¹| := by
    simpa [sub_add_cancel] using abs_add_le (S N - mertens N * (N : ℝ)⁻¹) (mertens N * (N : ℝ)⁻¹)
  calc |S N| ≤ C * (2 / (1 - θ)) * (N : ℝ) ^ (θ - 1) + C * (N : ℝ) ^ (θ - 1) :=
        hSN_split.trans (add_le_add htail_le hbdry_le)
    _ = C * (1 + 2 / (1 - θ)) * (N : ℝ) ^ (θ - 1) := by ring

/-- Under `RiemannHypothesis`, `moebiusRecipPartialSum N = O(N ^ (-(1/2) + ε))` for every `ε > 0`.
-/
theorem moebiusRecipPartialSum_isBigO_of_rh (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ArithmeticFunction.moebiusRecipPartialSum =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
  let η : ℝ := min ε (1 / 4)
  have hη_pos : 0 < η := lt_min hε (by norm_num)
  have hη_le_ε : η ≤ ε := min_le_left _ _
  have hθ0 : 0 < 1 / 2 + η := by linarith
  have hθ1 : 1 / 2 + η < 1 := by linarith [min_le_right ε (1 / 4)]
  obtain ⟨C, hC_pos, hC⟩ :=
    (_root_.ArithmeticFunction.riemannHypothesis_iff_norm_mertens_le.mp hRH) η hη_pos
  refine Asymptotics.isBigO_iff.mpr ⟨C * (1 + 2 / (1 - (1 / 2 + η))), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h1 := abs_moebiusRecipPartialSum_le_of_abs_mertens_le hC_pos.le hθ0 hθ1 hC hN1
  have hpow_le : (N : ℝ) ^ (1 / 2 + η - 1) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact h1.trans (mul_le_mul_of_nonneg_left hpow_le (by
    exact mul_nonneg hC_pos.le (by linarith [div_nonneg zero_le_two (by linarith : 0 ≤ 1 - (1 / 2 + η))])))

/-- **Converse Abel summation transfer**: if `|moebiusRecipPartialSum N| ≤ C * N ^ (θ - 1)` for
all `N ≥ 1` with `0 < θ ≤ 1`, then `|mertens x| ≤ C * (1 + 1 / θ) * x ^ θ` for all `x ≥ 1`. -/
theorem abs_mertens_le_of_abs_moebiusRecipPartialSum_le {C θ : ℝ} (hC : 0 ≤ C)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hS : ∀ N : ℕ, 1 ≤ N → |ArithmeticFunction.moebiusRecipPartialSum N| ≤ C * (N : ℝ) ^ (θ - 1))
    {x : ℝ} (hx : 1 ≤ x) :
    |mertens x| ≤ C * (1 + 1 / θ) * x ^ θ := by
  let N : ℕ := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hM_eq : mertens x =
      ArithmeticFunction.moebiusRecipPartialSum N * (N : ℝ) -
        ∑ n ∈ Finset.Ico 1 N, ArithmeticFunction.moebiusRecipPartialSum n := by
    rw [mertens_def]
    have hrew : ∀ n : ℕ, n ∈ Finset.Icc 1 N → ((μ n : ℝ) : ℝ) = ((μ n : ℝ) / (n : ℝ)) * (n : ℝ) := by
      intro n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : n ≠ 0)
      field_simp [hn0]
    rw [Finset.sum_congr rfl hrew, abel_sum_Icc (fun n ↦ (μ n : ℝ) / (n : ℝ)) (fun n ↦ (n : ℝ)) N]
    simp_rw [← ArithmeticFunction.moebiusRecipPartialSum_def]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    push_cast; ring
  have h1 : |ArithmeticFunction.moebiusRecipPartialSum N * (N : ℝ)| ≤ C * (N : ℝ) ^ θ := by
    rw [abs_mul, abs_of_nonneg hN_pos.le]
    calc |ArithmeticFunction.moebiusRecipPartialSum N| * (N : ℝ)
        ≤ (C * (N : ℝ) ^ (θ - 1)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right (hS N hN1) hN_pos.le
      _ = C * ((N : ℝ) ^ (θ - 1) * (N : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = C * (N : ℝ) ^ θ := by rw [← Real.rpow_add hN_pos]; congr 2; ring
  have h2 : |∑ n ∈ Finset.Ico 1 N, ArithmeticFunction.moebiusRecipPartialSum n| ≤
      C / θ * (N : ℝ) ^ θ := by
    calc |∑ n ∈ Finset.Ico 1 N, ArithmeticFunction.moebiusRecipPartialSum n|
        ≤ ∑ n ∈ Finset.Ico 1 N, |ArithmeticFunction.moebiusRecipPartialSum n| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ico 1 N, C * (n : ℝ) ^ (θ - 1) :=
          Finset.sum_le_sum fun n hn ↦ hS n (Finset.mem_Ico.mp hn).1
      _ = C * ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (θ - 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ C * ((N : ℝ) ^ θ / θ) :=
          mul_le_mul_of_nonneg_left (sum_Ico_rpow_le hθ0 hθ1 N) hC
      _ = C / θ * (N : ℝ) ^ θ := by ring
  have hMN : |mertens x| ≤ C * (1 + 1 / θ) * (N : ℝ) ^ θ := by
    rw [hM_eq]
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  exact hMN.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN_pos.le hNx hθ0.le)
    (mul_nonneg hC (by positivity)))

/-- **Reciprocal Möbius equivalence**: `RiemannHypothesis` holds if and only if for every
`ε > 0`, `∑_{n=1}^N μ(n)/n = O(N ^ (-(1/2) + ε))`. -/
theorem riemannHypothesis_iff_moebiusRecipPartialSum_isBigO :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε →
        ArithmeticFunction.moebiusRecipPartialSum =O[atTop]
          fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
  constructor
  · intro hRH ε hε
    exact moebiusRecipPartialSum_isBigO_of_rh hRH hε
  · intro h
    refine _root_.ArithmeticFunction.riemannHypothesis_of_forall_pos_mertens_isBigO fun ε hε ↦ ?_
    let η : ℝ := min ε (1 / 4)
    have hη_pos : 0 < η := lt_min hε (by norm_num)
    have hη_le_ε : η ≤ ε := min_le_left _ _
    have hθ0 : 0 < 1 / 2 + η := by linarith
    have hθ1 : 1 / 2 + η ≤ 1 := by linarith [min_le_right ε (1 / 4)]
    obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.mp (h η hη_pos)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC₀
    let C : ℝ := max (max C₀ 0) (∑ k ∈ Finset.Icc 1 N₀,
      |ArithmeticFunction.moebiusRecipPartialSum k| * (k : ℝ) ^ (1 - (1 / 2 + η)))
    have hC_nn : 0 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
    have hS : ∀ N : ℕ, 1 ≤ N →
        |ArithmeticFunction.moebiusRecipPartialSum N| ≤ C * (N : ℝ) ^ (1 / 2 + η - 1) := by
      intro N hN1
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
      by_cases hle : N₀ ≤ N
      · have hbd := hN₀ N hle
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hbd
        calc |ArithmeticFunction.moebiusRecipPartialSum N|
            ≤ C₀ * (N : ℝ) ^ (-(1 / 2 : ℝ) + η) := hbd
          _ ≤ C * (N : ℝ) ^ (-(1 / 2 : ℝ) + η) :=
              mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)
          _ = C * (N : ℝ) ^ (1 / 2 + η - 1) := by congr 2; ring
      · push Not at hle
        have hmem : N ∈ Finset.Icc 1 N₀ := Finset.mem_Icc.mpr ⟨hN1, hle.le⟩
        have hsingle : |ArithmeticFunction.moebiusRecipPartialSum N| * (N : ℝ) ^ (1 - (1 / 2 + η)) ≤ C :=
          (Finset.single_le_sum (f := fun k : ℕ ↦ |ArithmeticFunction.moebiusRecipPartialSum k| *
            (k : ℝ) ^ (1 - (1 / 2 + η))) (fun k _ ↦ by positivity) hmem).trans (le_max_right _ _)
        have hmul := mul_le_mul_of_nonneg_right hsingle
          (Real.rpow_nonneg hN_pos.le (1 / 2 + η - 1))
        rw [mul_assoc, ← Real.rpow_add hN_pos, show (1 - (1 / 2 + η)) + (1 / 2 + η - 1) = 0 by ring,
          Real.rpow_zero, mul_one] at hmul
        exact hmul
    refine Asymptotics.isBigO_iff.mpr ⟨C * (1 + 1 / (1 / 2 + η)), ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have h1 := abs_mertens_le_of_abs_moebiusRecipPartialSum_le hC_nn hθ0 hθ1 hS hx
    have hpow : x ^ (1 / 2 + η) ≤ x ^ (1 / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact h1.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hC_nn (by positivity)))

/-- Uniform bound with an existential constant corresponding to `riemannHypothesis_iff_moebiusRecipPartialSum_isBigO`. -/
theorem riemannHypothesis_iff_abs_moebiusRecipPartialSum_le :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
        |ArithmeticFunction.moebiusRecipPartialSum N| ≤ C * (N : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
  rw [riemannHypothesis_iff_moebiusRecipPartialSum_isBigO]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_iff.mp (h ε hε)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC₁
    let C : ℝ := max (max C₁ 1) (∑ k ∈ Finset.Icc 1 N₀,
      |ArithmeticFunction.moebiusRecipPartialSum k| * (k : ℝ) ^ (1 / 2 - ε))
    refine ⟨C, lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_left _ _)), fun N hN1 ↦ ?_⟩
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
    by_cases hle : N₀ ≤ N
    · have hbd := hN₀ N hle
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))
    · push Not at hle
      have hsingle : |ArithmeticFunction.moebiusRecipPartialSum N| * (N : ℝ) ^ (1 / 2 - ε) ≤ C :=
        (Finset.single_le_sum (f := fun k ↦ |ArithmeticFunction.moebiusRecipPartialSum k| *
          (k : ℝ) ^ (1 / 2 - ε)) (fun k _ ↦ by positivity)
          (Finset.mem_Icc.mpr ⟨hN1, hle.le⟩)).trans (le_max_right _ _)
      have hmul := mul_le_mul_of_nonneg_right hsingle
        (Real.rpow_nonneg hN_pos.le (-(1 / 2 : ℝ) + ε))
      rw [mul_assoc, ← Real.rpow_add hN_pos, show (1 / 2 - ε) + (-(1 / 2 : ℝ) + ε) = 0 by ring,
        Real.rpow_zero, mul_one] at hmul
      exact hmul
  · obtain ⟨C, _, hC⟩ := h ε hε
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with N hN1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact hC N hN1

/-! ### 3. Ordinary Convergence Abscissa of `L(μ, s)` -/

private lemma mertens_isBigO_of_LSeriesConverges_moebius {s : ℂ} (hs : 0 < s.re)
    (hconv : TauCeti.LSeriesConverges (fun n ↦ (μ n : ℂ)) s) :
    mertens =O[atTop] fun x : ℝ ↦ x ^ s.re := by
  obtain ⟨C, hC⟩ := (hconv.sum_Icc_isBigO_rpow hs).bound
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC
  refine Asymptotics.isBigO_iff.mpr ⟨max C 0, ?_⟩
  filter_upwards [eventually_ge_atTop (max (N₀ : ℝ) 1)] with x hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hN_ge : N₀ ≤ ⌊x⌋₊ := Nat.le_floor (le_trans (le_max_left _ _) hx)
  have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1)
  have hbd := hN₀ ⌊x⌋₊ hN_ge
  have hM_cast : ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (μ k : ℂ) = (mertens x : ℂ) := by
    rw [mertens_def]; push_cast; rfl
  rw [hM_cast, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hbd
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  calc |mertens x| ≤ C * (⌊x⌋₊ : ℝ) ^ s.re := hbd
    _ ≤ max C 0 * (⌊x⌋₊ : ℝ) ^ s.re :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * x ^ s.re :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) hs.le)
          (le_max_right _ _)

/-- **Unconditional abscissa lower bound**: because `ζ` has a nontrivial zero with `Re ρ ≥ 1 / 2`,
the ordinary convergence abscissa of `L(μ, s)` is at least `1 / 2`. -/
theorem half_le_abscissaOfConv_moebius :
    ((1 / 2 : ℝ) : EReal) ≤ TauCeti.LSeries.abscissaOfConv (fun n ↦ (μ n : ℂ)) := by
  by_contra! hlt
  obtain ⟨i₀⟩ := Complex.nonempty_zetaZeroIdx
  let i : Complex.ZetaZeroIdx :=
    if (Complex.zetaZeroVal i₀).re < 1 / 2 then Complex.zetaZeroOneSub i₀ else i₀
  have hstrip : 0 < (Complex.zetaZeroVal i).re ∧ (Complex.zetaZeroVal i).re < 1 ∧
      (Complex.zetaZeroVal i).im ≠ 0 := Complex.zetaZeroVal_mem_criticalStrip i
  have hre_ge : 1 / 2 ≤ (Complex.zetaZeroVal i).re := by
    dsimp only [i]
    split_ifs with hlt0
    · rw [Complex.zetaZeroVal_zetaZeroOneSub, Complex.sub_re, Complex.one_re]
      linarith
    · exact not_lt.mp hlt0
  have hξ0 : TauCeti.LFunctions.zetaEntireCompletion (Complex.zetaZeroVal i) = 0 :=
    Complex.zetaEntireCompletion_zetaZeroVal i
  have hne1 : Complex.zetaZeroVal i ≠ 1 := fun h ↦ by simp [h] at hstrip
  have hζ0 : riemannZeta (Complex.zetaZeroVal i) = 0 :=
    (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hstrip.1 hne1).mp hξ0
  obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hlt
  let σ : ℝ := max r (1 / 4)
  have hσ_gt : TauCeti.LSeries.abscissaOfConv (fun n ↦ (μ n : ℂ)) < (σ : EReal) :=
    lt_of_lt_of_le hr_gt (by exact_mod_cast le_max_left r (1 / 4))
  have hσ_lt : σ < 1 / 2 := max_lt (by exact_mod_cast hr_lt) (by norm_num)
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by norm_num) (le_max_right r (1 / 4))
  have hconv : TauCeti.LSeriesConverges (fun n ↦ (μ n : ℂ)) (σ : ℂ) :=
    TauCeti.LSeriesConverges_of_abscissaOfConv_lt_re (by simpa using hσ_gt)
  have hO := mertens_isBigO_of_LSeriesConverges_moebius (by simpa using hσ_pos) hconv
  simp only [Complex.ofReal_re] at hO
  exact _root_.ArithmeticFunction.riemannZeta_ne_zero_of_mertens_isBigO hO (lt_of_lt_of_le hσ_lt hre_ge) hne1 hζ0

/-- `RiemannHypothesis` holds if and only if the ordinary convergence abscissa of `L(μ, s)` is at
most `1 / 2`. -/
theorem riemannHypothesis_iff_abscissaOfConv_moebius_le_half :
    RiemannHypothesis ↔
      TauCeti.LSeries.abscissaOfConv (fun n ↦ (μ n : ℂ)) ≤ ((1 / 2 : ℝ) : EReal) := by
  constructor
  · intro hRH
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    obtain ⟨x, hx_gt, hxc⟩ := EReal.exists_between_coe_real hc
    have hx_gt' : 1 / 2 < x := by exact_mod_cast hx_gt
    have hO := _root_.ArithmeticFunction.mertens_isBigO_of_riemannHypothesis hRH (sub_pos.mpr hx_gt')
    have hO' : mertens =O[atTop] fun t : ℝ ↦ t ^ x := by
      simpa only [add_sub_cancel] using hO
    exact (_root_.ArithmeticFunction.abscissaOfConv_moebius_le_of_mertens_isBigO hO').trans hxc.le
  · intro hle
    refine _root_.ArithmeticFunction.riemannHypothesis_of_forall_pos_mertens_isBigO fun ε hε ↦ ?_
    have hlt : TauCeti.LSeries.abscissaOfConv (fun n ↦ (μ n : ℂ)) < ((1 / 2 + ε : ℝ) : EReal) :=
      hle.trans_lt (by exact_mod_cast (lt_add_of_pos_right (1 / 2 : ℝ) hε))
    have hconv : TauCeti.LSeriesConverges (fun n ↦ (μ n : ℂ)) ((1 / 2 + ε : ℝ) : ℂ) :=
      TauCeti.LSeriesConverges_of_abscissaOfConv_lt_re (by simpa using hlt)
    simpa only [Complex.ofReal_re] using
      mertens_isBigO_of_LSeriesConverges_moebius (by simp; linarith) hconv

/-- `RiemannHypothesis` holds if and only if the ordinary convergence abscissa of `L(μ, s)` equals
`1 / 2`. -/
theorem riemannHypothesis_iff_abscissaOfConv_moebius_eq_half :
    RiemannHypothesis ↔
      TauCeti.LSeries.abscissaOfConv (fun n ↦ (μ n : ℂ)) = ((1 / 2 : ℝ) : EReal) := by
  rw [riemannHypothesis_iff_abscissaOfConv_moebius_le_half]
  exact ⟨fun h ↦ le_antisymm h half_le_abscissaOfConv_moebius, fun h ↦ h.le⟩

/-- `RiemannHypothesis` holds if and only if `∑_{n ≥ 1} μ(n) n^{-s}` converges ordinarily for all
`s : ℂ` with `1 / 2 < s.re`. -/
theorem riemannHypothesis_iff_forall_LSeriesConverges_moebius :
    RiemannHypothesis ↔
      ∀ s : ℂ, 1 / 2 < s.re → TauCeti.LSeriesConverges (fun n ↦ (μ n : ℂ)) s := by
  rw [riemannHypothesis_iff_abscissaOfConv_moebius_le_half]
  constructor
  · intro hle s hs
    exact TauCeti.LSeriesConverges_of_abscissaOfConv_lt_re
      (hle.trans_lt (by exact_mod_cast hs))
  · intro h
    refine TauCeti.LSeries.abscissaOfConv_le_of_forall_lt_LSeriesConverges fun y hy ↦ ?_
    exact h (y : ℂ) (by simpa using EReal.coe_lt_coe_iff.mp hy)

/-! ### 4. Squarefree Integer Counting Function `Q(x)` and Axer / Hyperbola Bound under RH -/

/-- The summatory squarefree counting function `Q(x) = ∑_{1 ≤ n ≤ x} μ(n)^2`. -/
@[expose] noncomputable def squarefreeCount (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((μ n : ℝ) ^ 2)

/-- Definitional unfolding of `squarefreeCount`. -/
theorem squarefreeCount_def (x : ℝ) :
    squarefreeCount x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((μ n : ℝ) ^ 2) := rfl

/-- `squarefreeCount x` counts the squarefree integers in `{1, …, ⌊x⌋₊}`. -/
theorem squarefreeCount_eq_card_filter_squarefree (x : ℝ) :
    squarefreeCount x = (((Finset.Icc 1 ⌊x⌋₊).filter Squarefree).card : ℝ) := by
  rw [squarefreeCount_def, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hsq : Squarefree n
  · have hμ := _root_.ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
    simp only [hsq, ↓reduceIte, Nat.cast_one]
    exact_mod_cast hμ
  · have hμ : μ n = 0 := _root_.ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
    simp [hsq, hμ]

private lemma sum_Icc_sq_dvd_moebius_eq {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ d ^ 2 ∣ n), (μ d : ℝ) = ((μ n : ℝ) ^ 2) := by
  let r : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have hr_pos : 0 < r := Finset.prod_pos fun p hp ↦
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hr_sq_dvd : r ^ 2 ∣ n := by
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hr_pos.ne') (by omega)]
    intro p
    rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ n.primeFactors
    · have hfac : r.factorization p = n.factorization p / 2 := by
        rw [Nat.factorization_prod (fun q hq ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero),
          Finset.sum_apply']
        rw [Finset.sum_eq_single p]
        · rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            (Nat.prime_of_mem_primeFactors hp).factorization_self, mul_one]
        · intro q hq hqp
          have hq0 : q.factorization p = 0 := by
            by_cases hp' : p.Prime
            · exact Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
                hqp (((Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq)).mp hdvd).resolve_left
                  hp'.ne_one).symm
            · exact Nat.factorization_eq_zero_of_not_prime q hp'
          rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hq0, mul_zero]
        · intro hnot; exact absurd hp hnot
      rw [hfac]; omega
    · have hn0 : n.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      have hr0 : r.factorization p = 0 := by
        rw [Nat.factorization_prod (fun q hq ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero),
          Finset.sum_apply']
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hqp : q ≠ p := fun h ↦ hp (h ▸ hq)
        have hq0 : q.factorization p = 0 := by
          by_cases hp' : p.Prime
          · exact Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
              hqp (((Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq)).mp hdvd).resolve_left
                hp'.ne_one).symm
          · exact Nat.factorization_eq_zero_of_not_prime q hp'
        rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hq0, mul_zero]
      rw [hr0, hn0]
  have hd_iff : ∀ d : ℕ, d ∈ (Finset.Icc 1 N).filter (fun d ↦ d ^ 2 ∣ n) ↔ d ∈ r.divisors := by
    intro d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd1, _⟩, hd2⟩
      refine ⟨?_, hr_pos.ne'⟩
      rw [← Nat.factorization_le_iff_dvd (by omega) hr_pos.ne']
      intro p
      by_cases hp : p ∈ n.primeFactors
      · have hfac_r : r.factorization p = n.factorization p / 2 := by
          rw [Nat.factorization_prod (fun q hq ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero),
            Finset.sum_apply', Finset.sum_eq_single p]
          · rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
              (Nat.prime_of_mem_primeFactors hp).factorization_self, mul_one]
          · intro q hq hqp
            have hq0 : q.factorization p = 0 := by
              by_cases hp' : p.Prime
              · exact Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
                  hqp (((Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq)).mp hdvd).resolve_left
                    hp'.ne_one).symm
              · exact Nat.factorization_eq_zero_of_not_prime q hp'
            rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hq0, mul_zero]
          · intro hnot; exact absurd hp hnot
        have hfac_d2 := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 (by omega)) (by omega)).mpr hd2 p
        rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hfac_d2
        omega
      · by_cases hprime : p.Prime
        · have hp_dvd : ¬ p ∣ n := fun hdvd ↦
            hp (Nat.mem_primeFactors.mpr ⟨hprime, hdvd, by omega⟩)
          have hn0 : n.factorization p = 0 :=
            Nat.factorization_eq_zero_of_not_dvd hp_dvd
          have hd2_le := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 (by omega)) (by omega)).mpr hd2 p
          rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hn0] at hd2_le
          omega
        · rw [Nat.factorization_eq_zero_of_not_prime d hprime]
          exact Nat.zero_le _
    · rintro ⟨hd_dvd, _⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hr_pos
      have hdr : d ≤ r := Nat.le_of_dvd hr_pos hd_dvd
      have hsq_r : r ≤ n := by
        have hle := Nat.le_of_dvd (by omega) hr_sq_dvd
        exact (Nat.le_self_pow (by decide) r).trans hle
      have hd2_dvd : d ^ 2 ∣ n := (pow_dvd_pow_of_dvd hd_dvd 2).trans hr_sq_dvd
      exact ⟨⟨hd1, (hdr.trans hsq_r).trans hnN⟩, hd2_dvd⟩
  have hfilter_eq : (Finset.Icc 1 N).filter (fun d ↦ d ^ 2 ∣ n) = r.divisors := by
    ext d; exact hd_iff d
  rw [hfilter_eq]
  have hsum_mu : ∑ d ∈ r.divisors, (μ d : ℝ) = if r = 1 then 1 else 0 := by
    have hZ : ∑ d ∈ r.divisors, μ d = if r = 1 then 1 else 0 := by
      rw [← _root_.ArithmeticFunction.coe_mul_zeta_apply,
        _root_.ArithmeticFunction.moebius_mul_coe_zeta, _root_.ArithmeticFunction.one_apply]
    exact_mod_cast hZ
  rw [hsum_mu]
  by_cases hr1 : r = 1
  · have hsq : Squarefree n := by
      rw [Nat.squarefree_iff_factorization_le_one (by omega)]
      intro p
      by_cases hp : p ∈ n.primeFactors
      · have hr_fac : r.factorization p = 0 := by
          rw [hr1, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
        have hfac_eq : r.factorization p = n.factorization p / 2 := by
          rw [Nat.factorization_prod (fun q hq ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero),
            Finset.sum_apply', Finset.sum_eq_single p]
          · rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
              (Nat.prime_of_mem_primeFactors hp).factorization_self, mul_one]
          · intro q hq hqp
            have hq0 : q.factorization p = 0 := by
              by_cases hp' : p.Prime
              · exact Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
                  hqp (((Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq)).mp hdvd).resolve_left
                    hp'.ne_one).symm
              · exact Nat.factorization_eq_zero_of_not_prime q hp'
            rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hq0, mul_zero]
          · intro hnot; exact absurd hp hnot
        rw [hr_fac] at hfac_eq; omega
      · have hn0 : n.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        omega
    simp only [hr1, ↓reduceIte]
    exact_mod_cast (_root_.ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq).symm
  · have hnsq : ¬ Squarefree n := fun hsq ↦ hr1 <| by
      refine Finset.prod_eq_one fun p hp ↦ ?_
      have hfac := Nat.squarefree_iff_factorization_le_one (by omega) |>.mp hsq p
      have hdiv : n.factorization p / 2 = 0 := by omega
      rw [hdiv, pow_zero]
    simp only [hr1, ↓reduceIte, _root_.ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
    norm_num

/-- **Exact divisor identity for squarefree integers**: for `x ≥ 0`,
`squarefreeCount x = ∑ d ∈ Icc 1 (Nat.sqrt ⌊x⌋₊), μ(d) * ⌊x / d²⌋₊`. -/
theorem squarefreeCount_eq_sum_moebius_floor_div_sq {x : ℝ} (_hx : 0 ≤ x) :
    squarefreeCount x =
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt ⌊x⌋₊), (μ d : ℝ) * (⌊x / ((d : ℝ) ^ 2)⌋₊ : ℝ) := by
  let N : ℕ := ⌊x⌋₊
  have hfloor_div : ∀ d : ℕ, ⌊x / ((d : ℝ) ^ 2)⌋₊ = N / d ^ 2 := fun d ↦ by
    rw [← Nat.cast_pow, Nat.floor_div_natCast]
  simp_rw [hfloor_div]
  have hzero : ∀ d ∈ Finset.Icc 1 N, d ∉ Finset.Icc 1 (Nat.sqrt N) → N / d ^ 2 = 0 := by
    intro d hd hnot
    simp only [Finset.mem_Icc] at hd hnot
    have hd_gt : Nat.sqrt N < d := by omega
    have hns : N < d ^ 2 := by
      have := Nat.sqrt_lt'.mp hd_gt
      simpa [sq] using this
    exact Nat.div_eq_of_lt hns
  have hsqrt_le : Nat.sqrt N ≤ N := Nat.sqrt_le_self N
  have hext : ∑ d ∈ Finset.Icc 1 (Nat.sqrt N), (μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hsqrt_le) fun d hd hnot ↦ ?_
    rw [hzero d hd hnot]; simp
  rw [hext]; symm
  have hmult_count : ∀ d : ℕ, 1 ≤ d →
      ((N / d ^ 2 : ℕ) : ℝ) = ∑ n ∈ Finset.Icc 1 N, if d ^ 2 ∣ n then (1 : ℝ) else 0 := by
    intro d hd
    have hd2_pos : 0 < d ^ 2 := pow_pos hd 2
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj,
      ← show (Finset.Icc 1 (N / d ^ 2)).card = N / d ^ 2 by simp]
    refine Finset.card_bij (fun k _ ↦ k * d ^ 2) (fun k hk ↦ ?_)
      (fun a _ b _ h ↦ Nat.eq_of_mul_eq_mul_right hd2_pos h) fun n hn ↦ ?_
    · simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
      refine ⟨⟨Nat.mul_pos hk.1 hd2_pos, ?_⟩, dvd_mul_left _ _⟩
      exact (Nat.le_div_iff_mul_le hd2_pos).mp hk.2
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn.2 with ⟨k, rfl⟩
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hn
      have hk_le : k ≤ N / d ^ 2 := (Nat.le_div_iff_mul_le hd2_pos).mpr (by rw [mul_comm]; exact hn.1.2)
      exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk_le⟩, mul_comm _ _⟩
  calc ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ)
      = ∑ d ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (if d ^ 2 ∣ n then (μ d : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [hmult_count d (Finset.mem_Icc.mp hd).1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        split_ifs <;> ring
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, (if d ^ 2 ∣ n then (μ d : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ n ∈ Finset.Icc 1 N, ((μ n : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [← Finset.sum_filter]
        exact sum_Icc_sq_dvd_moebius_eq (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
    _ = squarefreeCount x := rfl

/-- **Unconditional elementary squarefree counting bound**: for every `x ≥ 1`,
`|squarefreeCount x - (6 / π²) * x| ≤ 3 * √x`. -/
theorem abs_squarefreeCount_sub_six_div_pi_sq_le_three_sqrt {x : ℝ} (hx : 1 ≤ x) :
    |squarefreeCount x - 6 / Real.pi ^ 2 * x| ≤ 3 * Real.sqrt x := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  let N : ℕ := ⌊x⌋₊
  let K : ℕ := Nat.sqrt N
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hK1 : 1 ≤ K := Nat.sqrt_pos.mpr hN1
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (Nat.cast_nonneg K) hx0]
    have h1 : K ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
    calc (K : ℝ) ^ 2 = ((K ^ 2 : ℕ) : ℝ) := by norm_cast
      _ ≤ (N : ℝ) := by exact_mod_cast h1
      _ ≤ x := Nat.floor_le hx0
  have hsqrt_lt_K1 : Real.sqrt x < (K : ℝ) + 1 := by
    have hx_lt_N1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    have hN_lt_K1 : N + 1 ≤ (K + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt N
      exact Nat.succ_le_of_lt (by simpa [sq] using this)
    have hx_lt : x < ((K : ℝ) + 1) ^ 2 := by
      have h1 : (N : ℝ) + 1 ≤ ((K + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hN_lt_K1
      push_cast at h1
      linarith
    exact Real.sqrt_lt' (by positivity) |>.mpr hx_lt
  rw [squarefreeCount_eq_sum_moebius_floor_div_sq hx0]
  have hfl_eq : ∀ d ∈ Finset.Icc 1 K,
      (⌊x / ((d : ℝ) ^ 2)⌋₊ : ℝ) = x / (d : ℝ) ^ 2 - Int.fract (x / ((d : ℝ) ^ 2)) := fun d _ ↦ by
    have hnonneg : 0 ≤ x / (d : ℝ) ^ 2 := by positivity
    have hflZ : (⌊x / (d : ℝ) ^ 2⌋ : ℤ) = (⌊x / (d : ℝ) ^ 2⌋₊ : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hnonneg,
        by exact_mod_cast Nat.lt_floor_add_one _⟩
    rw [Int.fract, hflZ]; push_cast; ring
  have hrew : (∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) * (⌊x / ((d : ℝ) ^ 2)⌋₊ : ℝ)) - 6 / Real.pi ^ 2 * x =
      x * (∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) / (d : ℝ) ^ 2 - 6 / Real.pi ^ 2) -
        ∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) * Int.fract (x / ((d : ℝ) ^ 2)) := by
    rw [Finset.sum_congr rfl fun d hd ↦ by rw [hfl_eq d hd, mul_sub], Finset.sum_sub_distrib]
    have hmul : ∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) * (x / (d : ℝ) ^ 2) =
        x * ∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) / (d : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hmul]; ring
  rw [hrew]
  have h1 : |x * (∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) / (d : ℝ) ^ 2 - 6 / Real.pi ^ 2)| ≤
      x / (K : ℝ) := by
    rw [abs_mul, abs_of_nonneg hx0]
    exact (mul_le_mul_of_nonneg_left (ArithmeticFunction.abs_sum_Icc_moebius_div_sq_sub_le hK1) hx0).trans_eq
      (by ring)
  have h2 : |∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) * Int.fract (x / ((d : ℝ) ^ 2))| ≤ (K : ℝ) := by
    calc |∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) * Int.fract (x / ((d : ℝ) ^ 2))|
        ≤ ∑ d ∈ Finset.Icc 1 K, |(μ d : ℝ) * Int.fract (x / ((d : ℝ) ^ 2))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 1 K, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (Int.fract_nonneg (x / ((d : ℝ) ^ 2)))]
          have hmu : |(μ d : ℝ)| ≤ 1 := by
            exact_mod_cast _root_.ArithmeticFunction.abs_moebius_le_one (n := d)
          calc |(μ d : ℝ)| * Int.fract (x / ((d : ℝ) ^ 2))
              ≤ 1 * 1 := mul_le_mul hmu (Int.fract_lt_one _).le (Int.fract_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = (K : ℝ) := by simp [Nat.card_Icc]
  have hxK_le : x / (K : ℝ) ≤ 2 * Real.sqrt x := by
    have hK1_le_2K : (K : ℝ) + 1 ≤ 2 * (K : ℝ) := by linarith [show (1 : ℝ) ≤ K by exact_mod_cast hK1]
    have hsqrt_le_2K : Real.sqrt x ≤ 2 * (K : ℝ) := hsqrt_lt_K1.le.trans hK1_le_2K
    rw [div_le_iff₀ hK_pos]
    calc x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx0).symm
      _ ≤ Real.sqrt x * (2 * (K : ℝ)) := mul_le_mul_of_nonneg_left hsqrt_le_2K (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt x * (K : ℝ) := by ring
  exact (abs_sub _ _).trans (by linarith)

private lemma tsum_moebius_div_sq_tail_le_of_mertens_le {C η : ℝ} (hC : 0 ≤ C)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hM : ∀ x : ℝ, 1 ≤ x → |mertens x| ≤ C * x ^ (1 / 2 + η)) {Y : ℕ} (hY : 1 ≤ Y) :
    |∑' d : ℕ, (μ (d + (Y + 1)) : ℝ) / ((d + (Y + 1) : ℕ) : ℝ) ^ 2| ≤
      C * 8 * (Y : ℝ) ^ (-((3 / 2 : ℝ) - η)) := by
  have hc := PaperLib.ArithmeticFunction.hasSum_moebius_div_sq
  have hY_pos : (0 : ℝ) < Y := by exact_mod_cast hY
  have hsum_tail : Summable (fun k : ℕ ↦ (μ (k + (Y + 1)) : ℝ) / ((k + (Y + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (Y + 1)).mpr hc.summable
  let θ : ℝ := 1 / 2 + η
  let α : ℝ := 3 / 2 - η
  have hθ0 : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ < 1 := by dsimp [θ]; linarith
  have hα_ge1 : 1 ≤ α := by dsimp [α]; linarith
  have hterm_diff_le : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ θ * (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤
        6 * ((n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α)) := by
    intro n hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-α)) (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
      fun t ht ↦ (Real.continuousAt_rpow_const t (-α)
        (Or.inl (hn_pos.trans_le ht.1).ne')).continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ),
        HasDerivAt (fun x : ℝ ↦ x ^ (-α)) (-α * t ^ (-α - 1)) t := fun t ht ↦
      Real.hasDerivAt_rpow_const (Or.inl (hn_pos.trans ht.1).ne')
    obtain ⟨c, hc_mem, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-α)) _ hlt hcont hderiv
    have hsub1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hslope
    have hdiff_rpow : (n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α) = α * c ^ (-α - 1) := by
      linarith
    have hc_pos : 0 < c := hn_pos.trans hc_mem.1
    have hge_c : ((n + 1 : ℕ) : ℝ) ^ (θ - 3) ≤ c ^ (-α - 1) := by
      have hexp : -α - 1 = θ - 3 := by dsimp [α, θ]; ring
      rw [hexp]
      exact Real.rpow_le_rpow_of_nonpos hc_pos hc_mem.2.le (by linarith)
    have hge_one : ((n + 1 : ℕ) : ℝ) ^ (θ - 3) ≤ (n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α) := by
      calc ((n + 1 : ℕ) : ℝ) ^ (θ - 3)
          ≤ 1 * c ^ (-α - 1) := by simpa using hge_c
        _ ≤ α * c ^ (-α - 1) := mul_le_mul_of_nonneg_right hα_ge1 (Real.rpow_nonneg hc_pos.le _)
        _ = (n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α) := hdiff_rpow.symm
    have hsq_diff : ((n + 1 : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2 = 2 * (n : ℝ) + 1 := by push_cast; ring
    have hinv_diff : ((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ =
        (2 * (n : ℝ) + 1) / ((n : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      rw [inv_sub_inv (pow_ne_zero 2 hn_pos.ne') (pow_ne_zero 2 hn1_pos.ne'), hsq_diff]
    have h2n1 : 2 * (n : ℝ) + 1 ≤ 3 * (n : ℝ) := by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1]
    have hn_ratio : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
    have h1_θ : ((n + 1 : ℕ) : ℝ) ^ (1 - θ) ≤ 2 * (n : ℝ) ^ (1 - θ) := by
      have h2_le : (2 : ℝ) ^ (1 - θ) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2)
      calc ((n + 1 : ℕ) : ℝ) ^ (1 - θ) ≤ (2 * (n : ℝ)) ^ (1 - θ) :=
            Real.rpow_le_rpow (by positivity) hn_ratio (by linarith)
        _ = (2 : ℝ) ^ (1 - θ) * (n : ℝ) ^ (1 - θ) := Real.mul_rpow zero_le_two hn_pos.le
        _ ≤ 2 * (n : ℝ) ^ (1 - θ) :=
            mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hn_pos.le _)
    have hnr : (n : ℝ) ^ (θ - 1) ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ (θ - 1) := by
      have hm := mul_le_mul_of_nonneg_right h1_θ (Real.rpow_nonneg hn_pos.le (θ - 1))
      rw [mul_assoc 2, ← Real.rpow_add hn_pos, show (1 - θ) + (θ - 1) = 0 by ring,
        Real.rpow_zero, mul_one] at hm
      have hm2 := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hn1_pos.le (θ - 1))
      rw [mul_right_comm, ← Real.rpow_add hn1_pos, show (1 - θ) + (θ - 1) = 0 by ring,
        Real.rpow_zero, one_mul] at hm2
      calc (n : ℝ) ^ (θ - 1) = (n : ℝ) ^ (θ - 1) := rfl
        _ ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ (θ - 1) := hm2
    calc (n : ℝ) ^ θ * (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)
        = ((n : ℝ) ^ θ * (2 * (n : ℝ) + 1)) / ((n : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
          rw [hinv_diff]; ring
      _ ≤ ((n : ℝ) ^ θ * (3 * (n : ℝ))) / ((n : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
          gcongr
      _ = 3 * ((n : ℝ) ^ (θ - 1) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
          have hr1 : (n : ℝ) ^ θ * (n : ℝ) = (n : ℝ) ^ (θ - 1) * (n : ℝ) ^ 2 := by
            have hn_eq : (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one (n : ℝ)).symm
            have h2_eq : (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast (n : ℝ) 2).symm
            calc (n : ℝ) ^ θ * (n : ℝ) = (n : ℝ) ^ θ * (n : ℝ) ^ (1 : ℝ) := by rw [← hn_eq]
              _ = (n : ℝ) ^ (θ + 1) := (Real.rpow_add hn_pos θ 1).symm
              _ = (n : ℝ) ^ ((θ - 1) + 2) := by congr 1; ring
              _ = (n : ℝ) ^ (θ - 1) * (n : ℝ) ^ (2 : ℝ) := Real.rpow_add hn_pos (θ - 1) 2
              _ = (n : ℝ) ^ (θ - 1) * (n : ℝ) ^ 2 := by rw [← h2_eq]
          rw [show (n : ℝ) ^ θ * (3 * (n : ℝ)) = 3 * ((n : ℝ) ^ θ * (n : ℝ)) by ring, hr1]
          field_simp [hn_pos.ne', hn1_pos.ne']
      _ ≤ 3 * ((2 * ((n + 1 : ℕ) : ℝ) ^ (θ - 1)) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
          gcongr
      _ = 6 * ((n + 1 : ℕ) : ℝ) ^ (θ - 3) := by
          rw [div_eq_mul_inv, ← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) 2, ← Real.rpow_neg hn1_pos.le,
            mul_assoc 2, ← Real.rpow_add hn1_pos,
            show θ - 1 + -((2 : ℕ) : ℝ) = θ - 3 by push_cast; ring]
          ring
      _ ≤ 6 * ((n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α)) := by
          gcongr
  have hpartial : ∀ M : ℕ, Y < M →
      |∑ d ∈ Finset.Ioc Y M, (μ d : ℝ) / (d : ℝ) ^ 2| ≤
        C * 8 * (Y : ℝ) ^ (-α) := by
    intro M hYM
    have hM1 : 1 ≤ M := hY.trans hYM.le
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
    have habel := abel_sum_Ioc (fun n ↦ (μ n : ℝ)) (fun n ↦ ((n : ℝ) ^ 2)⁻¹) hYM.le
    have hM_cast : ∀ k : ℕ, ∑ j ∈ Finset.Icc 1 k, (μ j : ℝ) = mertens (k : ℝ) := fun k ↦ by
      rw [mertens_natCast, mertensNat_def]; push_cast; rfl
    simp_rw [hM_cast] at habel
    simp_rw [div_eq_mul_inv]
    rw [habel]
    have hM_bd : |mertens M * ((M : ℝ) ^ 2)⁻¹| ≤ C * (Y : ℝ) ^ (-α) := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (M : ℝ)))]
      have hpow : (M : ℝ) ^ θ * ((M : ℝ) ^ 2)⁻¹ = (M : ℝ) ^ (-α) := by
        calc (M : ℝ) ^ θ * ((M : ℝ) ^ (2 : ℕ))⁻¹
            = (M : ℝ) ^ θ * ((M : ℝ) ^ (2 : ℝ))⁻¹ := by rw [← Real.rpow_natCast]; norm_num
          _ = (M : ℝ) ^ θ * (M : ℝ) ^ (-2 : ℝ) := by rw [Real.rpow_neg hM_pos.le 2]
          _ = (M : ℝ) ^ (θ + (-2)) := (Real.rpow_add hM_pos θ (-2)).symm
          _ = (M : ℝ) ^ (-α) := by congr 1; dsimp [θ, α]; ring
      have hmono : (M : ℝ) ^ (-α) ≤ (Y : ℝ) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hY_pos (by exact_mod_cast hYM.le) (by linarith)
      calc |mertens M| * ((M : ℝ) ^ 2)⁻¹
          ≤ C * (M : ℝ) ^ θ * ((M : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (hM (M : ℝ) (by exact_mod_cast hM1)) (by positivity)
        _ = C * ((M : ℝ) ^ θ * ((M : ℝ) ^ 2)⁻¹) := by ring
        _ = C * (M : ℝ) ^ (-α) := by rw [hpow]
        _ ≤ C * (Y : ℝ) ^ (-α) := mul_le_mul_of_nonneg_left hmono hC
    have hY_bd : |mertens Y * ((Y : ℝ) ^ 2)⁻¹| ≤ C * (Y : ℝ) ^ (-α) := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (Y : ℝ)))]
      have hpow : (Y : ℝ) ^ θ * ((Y : ℝ) ^ 2)⁻¹ = (Y : ℝ) ^ (-α) := by
        calc (Y : ℝ) ^ θ * ((Y : ℝ) ^ (2 : ℕ))⁻¹
            = (Y : ℝ) ^ θ * ((Y : ℝ) ^ (2 : ℝ))⁻¹ := by rw [← Real.rpow_natCast]; norm_num
          _ = (Y : ℝ) ^ θ * (Y : ℝ) ^ (-2 : ℝ) := by rw [Real.rpow_neg hY_pos.le 2]
          _ = (Y : ℝ) ^ (θ + (-2)) := (Real.rpow_add hY_pos θ (-2)).symm
          _ = (Y : ℝ) ^ (-α) := by congr 1; dsimp [θ, α]; ring
      calc |mertens Y| * ((Y : ℝ) ^ 2)⁻¹
          ≤ C * (Y : ℝ) ^ θ * ((Y : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (hM (Y : ℝ) (by exact_mod_cast hY)) (by positivity)
        _ = C * ((Y : ℝ) ^ θ * ((Y : ℝ) ^ 2)⁻¹) := by ring
        _ = C * (Y : ℝ) ^ (-α) := by rw [hpow]
    have hsum_bd : |∑ n ∈ Finset.Ico Y M,
        mertens n * (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)| ≤
        C * 6 * (Y : ℝ) ^ (-α) := by
      calc |∑ n ∈ Finset.Ico Y M,
            mertens n * (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)|
          ≤ ∑ n ∈ Finset.Ico Y M,
              |mertens n * (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Ico Y M, C * 6 * ((n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α)) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hn1 : 1 ≤ n := hY.trans (Finset.mem_Ico.mp hn).1
            have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
            have hsub_nn : 0 ≤ ((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
              rw [sub_nonneg]; exact inv_anti₀ (sq_pos_of_pos hn_pos) (by push_cast; nlinarith)
            rw [abs_mul, abs_of_nonneg hsub_nn]
            calc |mertens n| * (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)
                ≤ C * (n : ℝ) ^ θ * (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
                  mul_le_mul_of_nonneg_right (hM (n : ℝ) (by exact_mod_cast hn1)) hsub_nn
              _ = C * ((n : ℝ) ^ θ * (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)) := by ring
              _ ≤ C * (6 * ((n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α))) :=
                  mul_le_mul_of_nonneg_left (hterm_diff_le n hn1) hC
              _ = C * 6 * ((n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α)) := by ring
        _ = C * 6 * ((Y : ℝ) ^ (-α) - (M : ℝ) ^ (-α)) := by
            rw [← Finset.mul_sum]; congr 1
            simpa only [neg_sub_neg] using Finset.sum_Ico_sub (fun n : ℕ ↦ -(n : ℝ) ^ (-α)) hYM.le
        _ ≤ C * 6 * (Y : ℝ) ^ (-α) := by
            have hM_nn : 0 ≤ (M : ℝ) ^ (-α) := Real.rpow_nonneg (Nat.cast_nonneg M) _
            nlinarith
    have htri' : |mertens M * ((M : ℝ) ^ 2)⁻¹ - mertens Y * ((Y : ℝ) ^ 2)⁻¹ +
        ∑ n ∈ Finset.Ico Y M, mertens n * (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)| ≤
        |mertens M * ((M : ℝ) ^ 2)⁻¹| + |mertens Y * ((Y : ℝ) ^ 2)⁻¹| +
          |∑ n ∈ Finset.Ico Y M, mertens n * (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)| := by
      calc _ ≤ |mertens M * ((M : ℝ) ^ 2)⁻¹ - mertens Y * ((Y : ℝ) ^ 2)⁻¹| +
            |∑ n ∈ Finset.Ico Y M, mertens n * (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)| :=
            abs_add_le _ _
        _ ≤ (|mertens M * ((M : ℝ) ^ 2)⁻¹| + |mertens Y * ((Y : ℝ) ^ 2)⁻¹|) +
            |∑ n ∈ Finset.Ico Y M, mertens n * (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)| := by
            gcongr; exact abs_sub _ _
    linarith
  have htend_congr : Tendsto (fun m : ℕ ↦
      |∑ d ∈ Finset.Ioc Y (m + Y), (μ d : ℝ) / (d : ℝ) ^ 2|) atTop
      (𝓝 |∑' k : ℕ, (μ (k + (Y + 1)) : ℝ) / ((k + (Y + 1) : ℕ) : ℝ) ^ 2|) := by
    have h1 := hsum_tail.hasSum.tendsto_sum_nat.abs
    refine h1.congr fun m ↦ ?_
    congr 1
    symm
    have hIoc_ico : Finset.Ioc Y (m + Y) = Finset.Ico (Y + 1) (m + Y + 1) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [hIoc_ico, Finset.sum_Ico_eq_sum_range]
    have hsub : m + Y + 1 - (Y + 1) = m := by omega
    rw [hsub]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm k (Y + 1)]
  exact le_of_tendsto htend_congr
    ((eventually_ge_atTop 1).mono fun m hm ↦ hpartial (m + Y) (by omega))

/-- **Conditional squarefree counting bound (Axer / Montgomery–Vaughan under RH)**: assuming
`RiemannHypothesis`, for every `ε > 0`,
`squarefreeCount x - (6 / π²) * x = O(x ^ (2 / 5 + ε))` as `x → ∞`. -/
theorem squarefreeCount_error_isBigO_two_fifths_of_rh (hRH : RiemannHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ ↦ squarefreeCount x - 6 / Real.pi ^ 2 * x) =O[atTop]
      fun x : ℝ ↦ x ^ ((2 / 5 : ℝ) + ε) := by
  let η : ℝ := min ε (1 / 4)
  have hη0 : 0 < η := lt_min hε (by norm_num)
  have hη1 : η ≤ 1 / 4 := min_le_right _ _
  have hηε : η ≤ ε := min_le_left _ _
  obtain ⟨C, hC_pos, hM⟩ :=
    (_root_.ArithmeticFunction.riemannHypothesis_iff_norm_mertens_le.mp hRH) η hη0
  refine Asymptotics.isBigO_iff.mpr ⟨1 + 25 * C, ?_⟩
  filter_upwards [eventually_ge_atTop (32 : ℝ)] with x hx32
  have hx0 : 0 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  let N : ℕ := ⌊x⌋₊
  let K : ℕ := Nat.sqrt N
  let Y : ℕ := ⌊x ^ (2 / 5 : ℝ)⌋₊
  have hY_ge4 : 4 ≤ Y := by
    refine Nat.le_floor ?_
    have h32 : ((4 : ℕ) : ℝ) = (32 : ℝ) ^ (2 / 5 : ℝ) := by
      have : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      norm_num
    rw [h32]
    exact Real.rpow_le_rpow (by norm_num) hx32 (by norm_num)
  have hY1 : 1 ≤ Y := by omega
  have hY_pos : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hY_le_x25 : (Y : ℝ) ≤ x ^ (2 / 5 : ℝ) := Nat.floor_le (by positivity)
  have hx25_lt_Y1 : x ^ (2 / 5 : ℝ) < (Y : ℝ) + 1 := Nat.lt_floor_add_one _
  have hx25_ge4 : (4 : ℝ) ≤ x ^ (2 / 5 : ℝ) := by
    have : (4 : ℝ) = (32 : ℝ) ^ (2 / 5 : ℝ) := by
      have : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      norm_num
    rw [this]
    exact Real.rpow_le_rpow (by norm_num) hx32 (by norm_num)
  have hx_pow_fifth : (2 : ℝ) ≤ x ^ (1 / 5 : ℝ) := by
    have : (2 : ℝ) = (32 : ℝ) ^ (1 / 5 : ℝ) := by
      have : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      norm_num
    rw [this]
    exact Real.rpow_le_rpow (by norm_num) hx32 (by norm_num)
  have hY1_sq_le_N : (Y + 1) ^ 2 ≤ N := by
    have hY1_le : (Y : ℝ) + 1 ≤ (5 / 4 : ℝ) * x ^ (2 / 5 : ℝ) := by
      have : (Y : ℝ) + 1 ≤ x ^ (2 / 5 : ℝ) + 1 := by linarith
      linarith
    have hsq : ((Y : ℝ) + 1) ^ 2 ≤ (25 / 16 : ℝ) * x ^ (4 / 5 : ℝ) := by
      have h1 := pow_le_pow_left₀ (by positivity) hY1_le 2
      have hx45 : (x ^ (2 / 5 : ℝ)) ^ 2 = x ^ (4 / 5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; congr 1; norm_num
      nlinarith
    have hx_eq : x = x ^ (1 / 5 : ℝ) * x ^ (4 / 5 : ℝ) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    have h25 : (25 / 16 : ℝ) * x ^ (4 / 5 : ℝ) ≤ x - 1 := by
      have hx45_ge : (16 : ℝ) ≤ x ^ (4 / 5 : ℝ) := by
        have : x ^ (4 / 5 : ℝ) = (x ^ (2 / 5 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; congr 1; norm_num
        nlinarith
      nlinarith
    have hx_sub1 : x - 1 < (N : ℝ) := by linarith [Nat.lt_floor_add_one x]
    have hreal : ((Y + 1 : ℕ) : ℝ) ^ 2 < (N : ℝ) := by push_cast; linarith
    exact_mod_cast hreal.le
  have hYK : Y < K := by
    have h1 : Y + 1 ≤ K := Nat.le_sqrt'.mpr (by simpa [sq] using hY1_sq_le_N)
    omega
  -- Split Q(x) at d = Y
  rw [squarefreeCount_eq_sum_moebius_floor_div_sq hx0]
  have hIcc_split : Finset.Icc 1 K = Finset.Icc 1 Y ∪ Finset.Ioc Y K := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 Y) (Finset.Ioc Y K) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
  rw [hIcc_split, Finset.sum_union hdisj]
  -- Part Q1: 1 ≤ d ≤ Y
  have hQ1_rew : (∑ d ∈ Finset.Icc 1 Y, (μ d : ℝ) * (⌊x / ((d : ℝ) ^ 2)⌋₊ : ℝ)) - 6 / Real.pi ^ 2 * x =
      -x * (∑' k : ℕ, (μ (k + (Y + 1)) : ℝ) / ((k + (Y + 1) : ℕ) : ℝ) ^ 2) -
        ∑ d ∈ Finset.Icc 1 Y, (μ d : ℝ) * Int.fract (x / ((d : ℝ) ^ 2)) := by
    have hhc := PaperLib.ArithmeticFunction.hasSum_moebius_div_sq
    have hsum_split := hhc.summable.sum_add_tsum_nat_add (Y + 1)
    rw [hhc.tsum_eq] at hsum_split
    have hrange_eq : ∑ d ∈ Finset.range (Y + 1), (μ d : ℝ) / (d : ℝ) ^ 2 =
        ∑ d ∈ Finset.Icc 1 Y, (μ d : ℝ) / (d : ℝ) ^ 2 := by
      rw [Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le Y),
        Finset.sum_insert (by simp)]
      simp
    have htail_eq : ∑ d ∈ Finset.Icc 1 Y, (μ d : ℝ) / (d : ℝ) ^ 2 - 6 / Real.pi ^ 2 =
        - ∑' k : ℕ, (μ (k + (Y + 1)) : ℝ) / ((k + (Y + 1) : ℕ) : ℝ) ^ 2 := by
      linarith [hsum_split, hrange_eq]
    have hfl_eq : ∀ d ∈ Finset.Icc 1 Y,
        (⌊x / ((d : ℝ) ^ 2)⌋₊ : ℝ) = x / (d : ℝ) ^ 2 - Int.fract (x / ((d : ℝ) ^ 2)) := fun d _ ↦ by
      have hnn : 0 ≤ x / (d : ℝ) ^ 2 := by positivity
      have hflZ : (⌊x / (d : ℝ) ^ 2⌋ : ℤ) = (⌊x / (d : ℝ) ^ 2⌋₊ : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hnn,
          by exact_mod_cast Nat.lt_floor_add_one _⟩
      rw [Int.fract, hflZ]; push_cast; ring
    rw [Finset.sum_congr rfl fun d hd ↦ by rw [hfl_eq d hd, mul_sub], Finset.sum_sub_distrib]
    have hmul : ∑ d ∈ Finset.Icc 1 Y, (μ d : ℝ) * (x / (d : ℝ) ^ 2) =
        x * ∑ d ∈ Finset.Icc 1 Y, (μ d : ℝ) / (d : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul]
    calc x * ∑ d ∈ Finset.Icc 1 Y, (μ d : ℝ) / (d : ℝ) ^ 2 -
          ∑ d ∈ Finset.Icc 1 Y, (μ d : ℝ) * Int.fract (x / ((d : ℝ) ^ 2)) - 6 / Real.pi ^ 2 * x
        = x * (∑ d ∈ Finset.Icc 1 Y, (μ d : ℝ) / (d : ℝ) ^ 2 - 6 / Real.pi ^ 2) -
            ∑ d ∈ Finset.Icc 1 Y, (μ d : ℝ) * Int.fract (x / ((d : ℝ) ^ 2)) := by ring
      _ = x * (- ∑' k : ℕ, (μ (k + (Y + 1)) : ℝ) / ((k + (Y + 1) : ℕ) : ℝ) ^ 2) -
            ∑ d ∈ Finset.Icc 1 Y, (μ d : ℝ) * Int.fract (x / ((d : ℝ) ^ 2)) := by rw [htail_eq]
      _ = -x * (∑' k : ℕ, (μ (k + (Y + 1)) : ℝ) / ((k + (Y + 1) : ℕ) : ℝ) ^ 2) -
            ∑ d ∈ Finset.Icc 1 Y, (μ d : ℝ) * Int.fract (x / ((d : ℝ) ^ 2)) := by ring
  have hY_ge_45 : (4 / 5 : ℝ) * x ^ (2 / 5 : ℝ) ≤ (Y : ℝ) := by
    have hY_le_Y1 : (Y : ℝ) + 1 ≤ (5 / 4 : ℝ) * (Y : ℝ) := by
      have : (4 : ℝ) ≤ Y := by exact_mod_cast hY_ge4
      linarith
    linarith
  have hQ1_tail_bd :
      |-x * (∑' k : ℕ, (μ (k + (Y + 1)) : ℝ) / ((k + (Y + 1) : ℕ) : ℝ) ^ 2)| ≤
        16 * C * x ^ (2 / 5 + 2 * η / 5) := by
    rw [abs_mul, abs_neg, abs_of_nonneg hx0]
    have htl := tsum_moebius_div_sq_tail_le_of_mertens_le hC_pos.le hη0 hη1 hM hY1
    have hY_rpow : (Y : ℝ) ^ (-((3 / 2 : ℝ) - η)) ≤
        ((4 / 5 : ℝ) * x ^ (2 / 5 : ℝ)) ^ (-((3 / 2 : ℝ) - η)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hY_ge_45 (by linarith)
    have h45 : ((4 / 5 : ℝ) * x ^ (2 / 5 : ℝ)) ^ (-((3 / 2 : ℝ) - η)) ≤
        2 * x ^ (-((3 / 5 : ℝ) - 2 * η / 5)) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      have hc : (4 / 5 : ℝ) ^ (-((3 / 2 : ℝ) - η)) ≤ 2 := by
        have h1 : (4 / 5 : ℝ) ^ (-((3 / 2 : ℝ) - η)) ≤ (4 / 5 : ℝ) ^ (-2 : ℝ) := by
          exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        have h2 : (4 / 5 : ℝ) ^ (-2 : ℝ) = (25 / 16 : ℝ) := by norm_num
        linarith
      have hp : (x ^ (2 / 5 : ℝ)) ^ (-((3 / 2 : ℝ) - η)) = x ^ (-((3 / 5 : ℝ) - 2 * η / 5)) := by
        rw [← Real.rpow_mul hx0]; congr 1; ring
      rw [hp]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    have hx_comb : x * x ^ (-((3 / 5 : ℝ) - 2 * η / 5)) = x ^ (2 / 5 + 2 * η / 5) := by
      conv_lhs => arg 1; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    calc x * |∑' k : ℕ, (μ (k + (Y + 1)) : ℝ) / ((k + (Y + 1) : ℕ) : ℝ) ^ 2|
        ≤ x * (C * 8 * (Y : ℝ) ^ (-((3 / 2 : ℝ) - η))) :=
          mul_le_mul_of_nonneg_left htl hx0
      _ ≤ x * (C * 8 * (2 * x ^ (-((3 / 5 : ℝ) - 2 * η / 5)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hY_rpow.trans h45) (by positivity)) hx0
      _ = 16 * C * (x * x ^ (-((3 / 5 : ℝ) - 2 * η / 5))) := by ring
      _ = 16 * C * x ^ (2 / 5 + 2 * η / 5) := by rw [hx_comb]
  have hQ1_fract_bd :
      |∑ d ∈ Finset.Icc 1 Y, (μ d : ℝ) * Int.fract (x / ((d : ℝ) ^ 2))| ≤
        x ^ (2 / 5 + 2 * η / 5) := by
    have hsum_le : |∑ d ∈ Finset.Icc 1 Y, (μ d : ℝ) * Int.fract (x / ((d : ℝ) ^ 2))| ≤ (Y : ℝ) := by
      calc _ ≤ ∑ d ∈ Finset.Icc 1 Y, |(μ d : ℝ) * Int.fract (x / ((d : ℝ) ^ 2))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ Finset.Icc 1 Y, (1 : ℝ) := Finset.sum_le_sum fun d _ ↦ by
            rw [abs_mul, abs_of_nonneg (Int.fract_nonneg (x / ((d : ℝ) ^ 2)))]
            have hmu : |(μ d : ℝ)| ≤ 1 := by
              exact_mod_cast _root_.ArithmeticFunction.abs_moebius_le_one (n := d)
            calc |(μ d : ℝ)| * Int.fract (x / ((d : ℝ) ^ 2))
                ≤ 1 * 1 := mul_le_mul hmu (Int.fract_lt_one _).le (Int.fract_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        _ = (Y : ℝ) := by simp [Nat.card_Icc]
    exact hsum_le.trans (hY_le_x25.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)))
  -- Part Q2: Y < d ≤ K
  let Mmax : ℕ := N / (Y + 1) ^ 2
  have hQ2_swap :
      ∑ d ∈ Finset.Ioc Y K, (μ d : ℝ) * (⌊x / ((d : ℝ) ^ 2)⌋₊ : ℝ) =
        ∑ k ∈ Finset.Icc 1 Mmax,
          ∑ d ∈ Finset.Ioc Y (Nat.sqrt (N / k)), (μ d : ℝ) := by
    have hfl_div : ∀ d : ℕ, ⌊x / ((d : ℝ) ^ 2)⌋₊ = N / d ^ 2 := fun d ↦ by
      rw [← Nat.cast_pow, Nat.floor_div_natCast]
    simp_rw [hfl_div]
    have hcount_k : ∀ d ∈ Finset.Ioc Y K,
        ((N / d ^ 2 : ℕ) : ℝ) = ∑ k ∈ Finset.Icc 1 Mmax, (if d ≤ Nat.sqrt (N / k) then (1 : ℝ) else 0) := by
      intro d hd
      have hd1 : Y + 1 ≤ d := (Finset.mem_Ioc.mp hd).1
      have hd_pos : 0 < d := by omega
      have hdiv_le_Mmax : N / d ^ 2 ≤ Mmax := Nat.div_le_div_left (Nat.pow_le_pow_left hd1 2) (by positivity)
      have hiff : ∀ k : ℕ, 1 ≤ k → (d ≤ Nat.sqrt (N / k) ↔ k ≤ N / d ^ 2) := by
        intro k hk1
        rw [Nat.le_sqrt', Nat.le_div_iff_mul_le hk1, Nat.le_div_iff_mul_le (pow_pos hd_pos 2),
          sq, mul_comm k (d * d)]
      have hfilter_eq : (Finset.Icc 1 Mmax).filter (fun k ↦ d ≤ Nat.sqrt (N / k)) = Finset.Icc 1 (N / d ^ 2) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hk1, _⟩, hd_k⟩
          exact ⟨hk1, (hiff k hk1).mp hd_k⟩
        · rintro ⟨hk1, hk_le⟩
          exact ⟨⟨hk1, hk_le.trans hdiv_le_Mmax⟩, (hiff k hk1).mpr hk_le⟩
      rw [← Finset.sum_filter, hfilter_eq, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
      simp
    calc ∑ d ∈ Finset.Ioc Y K, (μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ)
        = ∑ d ∈ Finset.Ioc Y K, ∑ k ∈ Finset.Icc 1 Mmax,
            (if d ≤ Nat.sqrt (N / k) then (μ d : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          rw [hcount_k d hd, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs <;> ring
      _ = ∑ k ∈ Finset.Icc 1 Mmax, ∑ d ∈ Finset.Ioc Y K,
            (if d ≤ Nat.sqrt (N / k) then (μ d : ℝ) else 0) := Finset.sum_comm
      _ = ∑ k ∈ Finset.Icc 1 Mmax, ∑ d ∈ Finset.Ioc Y (Nat.sqrt (N / k)), (μ d : ℝ) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hsqrt_le : Nat.sqrt (N / k) ≤ K := Nat.sqrt_le_sqrt (Nat.div_le_self N k)
          ext d
          simp only [Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨fun ⟨⟨hdY, _⟩, hdk⟩ ↦ ⟨hdY, hdk⟩, fun ⟨hdY, hdk⟩ ↦ ⟨⟨hdY, hdk.trans hsqrt_le⟩, hdk⟩⟩
  have hQ2_bd : |∑ d ∈ Finset.Ioc Y K, (μ d : ℝ) * (⌊x / ((d : ℝ) ^ 2)⌋₊ : ℝ)| ≤
      8 * C * x ^ (2 / 5 + 2 * η / 5) := by
    rw [hQ2_swap]
    have hMmax_le : (Mmax : ℝ) ≤ x ^ (1 / 5 : ℝ) := by
      have hN_le : (N : ℝ) ≤ x := Nat.floor_le hx0
      have hY1_sq : x ^ (4 / 5 : ℝ) ≤ ((Y + 1 : ℕ) : ℝ) ^ 2 := by
        have h1 : x ^ (2 / 5 : ℝ) ≤ ((Y + 1 : ℕ) : ℝ) := by push_cast; exact hx25_lt_Y1.le
        calc x ^ (4 / 5 : ℝ) = (x ^ (2 / 5 : ℝ)) ^ 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; congr 1; norm_num
          _ ≤ ((Y + 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have hMmax1 : (Mmax : ℝ) ≤ (N : ℝ) / ((Y + 1 : ℕ) : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self N ((Y + 1) ^ 2)
      calc (Mmax : ℝ) ≤ (N : ℝ) / ((Y + 1 : ℕ) : ℝ) ^ 2 := hMmax1
        _ ≤ x / x ^ (4 / 5 : ℝ) := div_le_div₀ hx0 hN_le (by positivity) hY1_sq
        _ = x ^ (1 / 5 : ℝ) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hx0]
            conv_lhs => arg 1; rw [← Real.rpow_one x]
            rw [← Real.rpow_add hx_pos]; congr 1; norm_num
    have hterm_k : ∀ k ∈ Finset.Icc 1 Mmax,
        |∑ d ∈ Finset.Ioc Y (Nat.sqrt (N / k)), (μ d : ℝ)| ≤
          2 * C * x ^ (1 / 4 + η / 2) * (k : ℝ) ^ (-(1 / 4 + η / 2)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
      by_cases hYk : Y < Nat.sqrt (N / k)
      · let S := Nat.sqrt (N / k)
        have hS_pos : 1 ≤ S := by omega
        have hdiff_eq : ∑ d ∈ Finset.Ioc Y S, (μ d : ℝ) = mertens S - mertens Y := by
          have hsub : Finset.Icc 1 S = Finset.Icc 1 Y ∪ Finset.Ioc Y S := by
            ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
          have hdisj' : Disjoint (Finset.Icc 1 Y) (Finset.Ioc Y S) := by
            rw [Finset.disjoint_left]; intro d h1 h2
            have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
          have hS_eq : mertens S = ∑ d ∈ Finset.Icc 1 S, (μ d : ℝ) := by
            rw [mertens_natCast, mertensNat_def]; push_cast; rfl
          have hY_eq : mertens Y = ∑ d ∈ Finset.Icc 1 Y, (μ d : ℝ) := by
            rw [mertens_natCast, mertensNat_def]; push_cast; rfl
          rw [hS_eq, hY_eq, hsub, Finset.sum_union hdisj']; ring
        have hS_le : (S : ℝ) ≤ (x / k) ^ (1 / 2 : ℝ) := by
          have h1 : (S : ℝ) ^ 2 ≤ x / k := by
            have : S ^ 2 ≤ N / k := by simpa [sq] using Nat.sqrt_le (N / k)
            have h2 : (S ^ 2 : ℝ) ≤ (N / k : ℕ) := by exact_mod_cast this
            have h3 : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / k := by
              rw [le_div_iff₀ hk_pos]; exact_mod_cast Nat.div_mul_le_self N k
            have h4 : (N : ℝ) / k ≤ x / k := div_le_div_of_nonneg_right (Nat.floor_le hx0) hk_pos.le
            exact_mod_cast h2.trans (h3.trans h4)
          rw [← Real.sqrt_eq_rpow]
          exact (Real.le_sqrt (Nat.cast_nonneg _) (by positivity)).mpr h1
        have hS_rpow : (S : ℝ) ^ (1 / 2 + η) ≤ x ^ (1 / 4 + η / 2) * (k : ℝ) ^ (-(1 / 4 + η / 2)) := by
          have h1 : (S : ℝ) ^ (1 / 2 + η) ≤ ((x / k) ^ (1 / 2 : ℝ)) ^ (1 / 2 + η) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hS_le (by linarith)
          have h2 : ((x / k) ^ (1 / 2 : ℝ)) ^ (1 / 2 + η) =
              (x / k) ^ (1 / 4 + η / 2) := by
            rw [← Real.rpow_mul (by positivity)]; congr 1; ring
          have h3 : (x / k) ^ (1 / 4 + η / 2) =
              x ^ (1 / 4 + η / 2) * (k : ℝ) ^ (-(1 / 4 + η / 2)) := by
            rw [Real.div_rpow hx0 hk_pos.le, div_eq_mul_inv, Real.rpow_neg hk_pos.le]
          exact h1.trans (h2.trans h3).le
        have hY_rpow : (Y : ℝ) ^ (1 / 2 + η) ≤ x ^ (1 / 4 + η / 2) * (k : ℝ) ^ (-(1 / 4 + η / 2)) := by
          have hYS : (Y : ℝ) ≤ (S : ℝ) := by exact_mod_cast hYk.le
          exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hYS (by linarith)).trans hS_rpow
        rw [hdiff_eq]
        calc |mertens S - mertens Y| ≤ |mertens S| + |mertens Y| := abs_sub _ _
          _ ≤ C * (S : ℝ) ^ (1 / 2 + η) + C * (Y : ℝ) ^ (1 / 2 + η) :=
              add_le_add (hM S (by exact_mod_cast hS_pos)) (hM Y (by exact_mod_cast hY1))
          _ ≤ 2 * C * (x ^ (1 / 4 + η / 2) * (k : ℝ) ^ (-(1 / 4 + η / 2))) := by
              nlinarith [hS_rpow, hY_rpow]
          _ = 2 * C * x ^ (1 / 4 + η / 2) * (k : ℝ) ^ (-(1 / 4 + η / 2)) := by ring
      · have hempty : Finset.Ioc Y (Nat.sqrt (N / k)) = ∅ :=
          Finset.Ioc_eq_empty (by omega)
        rw [hempty, Finset.sum_empty, abs_zero]
        positivity
    let α₂ : ℝ := 3 / 4 - η / 2
    have hα₂0 : 0 < α₂ := by dsimp [α₂]; linarith
    have hα₂1 : α₂ ≤ 1 := by dsimp [α₂]; linarith
    have hα₂_ge : 1 / 2 ≤ α₂ := by dsimp [α₂]; linarith
    have hsum_k : ∑ k ∈ Finset.Icc 1 Mmax, (k : ℝ) ^ (-(1 / 4 + η / 2)) ≤ 4 * x ^ (3 / 20 - η / 10) := by
      have hIcc_Ico : Finset.Icc 1 Mmax = Finset.Ico 1 (Mmax + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIcc_Ico]
      have hexp : -(1 / 4 + η / 2) = α₂ - 1 := by dsimp [α₂]; ring
      simp_rw [hexp]
      have h1 := sum_Ico_rpow_le hα₂0 hα₂1 (Mmax + 1)
      have hMmax1_le : ((Mmax + 1 : ℕ) : ℝ) ≤ 2 * x ^ (1 / 5 : ℝ) := by
        have hMmax_ge : (1 : ℝ) ≤ x ^ (1 / 5 : ℝ) := by linarith
        push_cast; linarith
      have h2 : ((Mmax + 1 : ℕ) : ℝ) ^ α₂ / α₂ ≤ (2 ^ α₂ / (1 / 2)) * (x ^ (1 / 5 : ℝ)) ^ α₂ := by
        have hp : ((Mmax + 1 : ℕ) : ℝ) ^ α₂ ≤ (2 * x ^ (1 / 5 : ℝ)) ^ α₂ :=
          Real.rpow_le_rpow (by positivity) hMmax1_le hα₂0.le
        rw [Real.mul_rpow zero_le_two (by positivity)] at hp
        exact div_le_div₀ (by positivity) hp (by norm_num) hα₂_ge |>.trans_eq (by ring)
      have h3 : (2 : ℝ) ^ α₂ / (1 / 2) ≤ 4 := by
        have h2a : (2 : ℝ) ^ α₂ ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le one_le_two hα₂1).trans_eq (Real.rpow_one 2)
        linarith
      have hx_pow : (x ^ (1 / 5 : ℝ)) ^ α₂ = x ^ (3 / 20 - η / 10) := by
        rw [← Real.rpow_mul hx0]; congr 1; dsimp [α₂]; ring
      exact h1.trans (h2.trans (by rw [hx_pow]; gcongr))
    have hx_comb : x ^ (1 / 4 + η / 2) * x ^ (3 / 20 - η / 10) = x ^ (2 / 5 + 2 * η / 5) := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    calc |∑ k ∈ Finset.Icc 1 Mmax, ∑ d ∈ Finset.Ioc Y (Nat.sqrt (N / k)), (μ d : ℝ)|
        ≤ ∑ k ∈ Finset.Icc 1 Mmax, |∑ d ∈ Finset.Ioc Y (Nat.sqrt (N / k)), (μ d : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 Mmax, (2 * C * x ^ (1 / 4 + η / 2) * (k : ℝ) ^ (-(1 / 4 + η / 2))) :=
          Finset.sum_le_sum hterm_k
      _ = (2 * C * x ^ (1 / 4 + η / 2)) * ∑ k ∈ Finset.Icc 1 Mmax, (k : ℝ) ^ (-(1 / 4 + η / 2)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * C * x ^ (1 / 4 + η / 2)) * (4 * x ^ (3 / 20 - η / 10)) :=
          mul_le_mul_of_nonneg_left hsum_k (by positivity)
      _ = 8 * C * (x ^ (1 / 4 + η / 2) * x ^ (3 / 20 - η / 10)) := by ring
      _ = 8 * C * x ^ (2 / 5 + 2 * η / 5) := by rw [hx_comb]
  have htotal : |(∑ d ∈ Finset.Icc 1 Y, (μ d : ℝ) * (⌊x / ((d : ℝ) ^ 2)⌋₊ : ℝ) +
        ∑ d ∈ Finset.Ioc Y K, (μ d : ℝ) * (⌊x / ((d : ℝ) ^ 2)⌋₊ : ℝ)) -
        6 / Real.pi ^ 2 * x| ≤ (1 + 25 * C) * x ^ (2 / 5 + 2 * η / 5) := by
    have hsplit : (∑ d ∈ Finset.Icc 1 Y, (μ d : ℝ) * (⌊x / ((d : ℝ) ^ 2)⌋₊ : ℝ) +
          ∑ d ∈ Finset.Ioc Y K, (μ d : ℝ) * (⌊x / ((d : ℝ) ^ 2)⌋₊ : ℝ)) -
          6 / Real.pi ^ 2 * x =
        ((∑ d ∈ Finset.Icc 1 Y, (μ d : ℝ) * (⌊x / ((d : ℝ) ^ 2)⌋₊ : ℝ)) - 6 / Real.pi ^ 2 * x) +
          ∑ d ∈ Finset.Ioc Y K, (μ d : ℝ) * (⌊x / ((d : ℝ) ^ 2)⌋₊ : ℝ) := by ring
    rw [hsplit]
    have hQ1_total :
        |(∑ d ∈ Finset.Icc 1 Y, (μ d : ℝ) * (⌊x / ((d : ℝ) ^ 2)⌋₊ : ℝ)) - 6 / Real.pi ^ 2 * x| ≤
          (1 + 16 * C) * x ^ (2 / 5 + 2 * η / 5) := by
      rw [hQ1_rew]
      exact (abs_sub _ _).trans (by linarith [hQ1_tail_bd, hQ1_fract_bd])
    calc _ ≤ |(∑ d ∈ Finset.Icc 1 Y, (μ d : ℝ) * (⌊x / ((d : ℝ) ^ 2)⌋₊ : ℝ)) - 6 / Real.pi ^ 2 * x| +
          |∑ d ∈ Finset.Ioc Y K, (μ d : ℝ) * (⌊x / ((d : ℝ) ^ 2)⌋₊ : ℝ)| := abs_add_le _ _
      _ ≤ (1 + 16 * C) * x ^ (2 / 5 + 2 * η / 5) + 8 * C * x ^ (2 / 5 + 2 * η / 5) :=
          add_le_add hQ1_total hQ2_bd
      _ ≤ (1 + 25 * C) * x ^ (2 / 5 + 2 * η / 5) := by
          have : 0 ≤ C * x ^ (2 / 5 + 2 * η / 5) := by positivity
          linarith
  have hx_mono : x ^ (2 / 5 + 2 * η / 5) ≤ x ^ ((2 / 5 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 _)]
  exact htotal.trans (mul_le_mul_of_nonneg_left hx_mono (by positivity))

/-- Uniform bound with an existential constant corresponding to `squarefreeCount_error_isBigO_two_fifths_of_rh`. -/
theorem exists_abs_squarefreeCount_sub_le_two_fifths_of_rh (hRH : RiemannHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |squarefreeCount x - 6 / Real.pi ^ 2 * x| ≤ C * x ^ ((2 / 5 : ℝ) + ε) := by
  obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.mp (squarefreeCount_error_isBigO_two_fifths_of_rh hRH hε)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hC₀
  let X₁ : ℝ := max X₀ 1
  let C : ℝ := max C₀ (2 * X₁)
  have hX₁_pos : 0 < X₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun x hx1 ↦ ?_⟩
  by_cases hge : X₁ ≤ x
  · have hbd := hX₀ x ((le_max_left X₀ 1).trans hge)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hge
    have hsq : 0 ≤ squarefreeCount x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq_le : squarefreeCount x ≤ x := by
      calc squarefreeCount x ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) :=
            Finset.sum_le_sum fun n _ ↦ by
              have h1 : |(μ n : ℝ)| ≤ 1 := by
                exact_mod_cast _root_.ArithmeticFunction.abs_moebius_le_one (n := n)
              have h2 := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
              simpa using h2
        _ = (⌊x⌋₊ : ℝ) := by simp [Nat.card_Icc]
        _ ≤ x := Nat.floor_le (by linarith)
    have hpi : (6 : ℝ) / Real.pi ^ 2 ≤ 1 := by
      have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      rw [div_le_one (pow_pos Real.pi_pos 2)]; nlinarith
    have herr : |squarefreeCount x - 6 / Real.pi ^ 2 * x| ≤ 2 * x := by
      have h6 : 0 ≤ 6 / Real.pi ^ 2 * x := by positivity
      have h6_le : 6 / Real.pi ^ 2 * x ≤ x := mul_le_of_le_one_left (by linarith) hpi
      rw [abs_le]; constructor <;> linarith
    have hrpow : 1 ≤ x ^ ((2 / 5 : ℝ) + ε) := Real.one_le_rpow hx1 (by positivity)
    calc |squarefreeCount x - 6 / Real.pi ^ 2 * x| ≤ 2 * x := herr
      _ ≤ 2 * X₁ := by linarith
      _ ≤ C := le_max_right _ _
      _ ≤ C * x ^ ((2 / 5 : ℝ) + ε) := le_mul_of_one_le_right hC_pos.le hrpow

end MathPapers.MertensFareyLi

