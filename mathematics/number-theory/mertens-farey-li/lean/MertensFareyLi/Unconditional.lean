module

public import MertensFareyLi.Core
public import PaperLib.NumberTheory.LSeries.RiemannHypothesis

import PaperLib.NumberTheory.MoebiusAsymptotics.LittlewoodRH

/-!
# Mertens Function, Farey Sequences, and Li's Criterion (PaperLib RH Instantiation)

This file is the single module in `MertensFareyLi` that imports
`PaperLib.NumberTheory.LSeries.RiemannHypothesis`, instantiating the conditional results from
`MertensFareyLi.Core` using `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`. All fourteen
corollaries depend on PaperLib's registered RH axiom. The core equivalences do not.
-/

public section

open Filter
open scoped Asymptotics
open PaperLib.ArithmeticFunction

namespace MathPapers.MertensFareyLi.Unconditional

/-- PaperLib RH implies the Mertens bound `|M(x)| ≤ C_ε x^{1/2 + ε}` for all `x ≥ 1`. -/
theorem mertens_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |PaperLib.ArithmeticFunction.mertens x| ≤ C * x ^ (1 / 2 + ε) :=
  (_root_.ArithmeticFunction.riemannHypothesis_iff_norm_mertens_le.mp
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero) ε hε

/-- PaperLib RH implies the asymptotic bound `∑_{n=1}^N μ(n)/n = O_ε(N^{-1/2 + ε})`. -/
theorem moebiusRecipPartialSum_isBigO {ε : ℝ} (hε : 0 < ε) :
    ArithmeticFunction.moebiusRecipPartialSum =O[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
  MathPapers.MertensFareyLi.moebiusRecipPartialSum_isBigO_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hε

/-- Uniform reciprocal Möbius bound `|∑_{n=1}^N μ(n)/n| ≤ C_ε N^{-1/2 + ε}` for `N ≥ 1`. -/
theorem abs_moebiusRecipPartialSum_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      |ArithmeticFunction.moebiusRecipPartialSum N| ≤ C * (N : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
  (MathPapers.MertensFareyLi.riemannHypothesis_iff_abs_moebiusRecipPartialSum_le.mp
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero) ε hε

/-- Exact ordinary convergence abscissa of `L(μ, s)`: `σ_c(μ) = 1 / 2`. -/
theorem abscissaOfConv_moebius_eq_half :
    TauCeti.LSeries.abscissaOfConv (fun n ↦ (ArithmeticFunction.moebius n : ℂ)) =
      ((1 / 2 : ℝ) : EReal) :=
  MathPapers.MertensFareyLi.riemannHypothesis_iff_abscissaOfConv_moebius_eq_half.mp
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Ordinary convergence of `∑_{n ≥ 1} μ(n)/n^s` throughout the half-plane `Re(s) > 1 / 2`. -/
theorem LSeriesConverges_moebius {s : ℂ} (hs : 1 / 2 < s.re) :
    TauCeti.LSeriesConverges (fun n ↦ (ArithmeticFunction.moebius n : ℂ)) s :=
  (MathPapers.MertensFareyLi.riemannHypothesis_iff_forall_LSeriesConverges_moebius.mp
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero) s hs

/-- PaperLib RH implies the Axer squarefree error bound `Q(x) - (6/π²) x = O_ε(x^{2/5 + ε})`. -/
theorem squarefreeCount_error_isBigO_two_fifths {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ ↦ squarefreeCount x - 6 / Real.pi ^ 2 * x) =O[atTop]
      fun x : ℝ ↦ x ^ ((2 / 5 : ℝ) + ε) :=
  MathPapers.MertensFareyLi.squarefreeCount_error_isBigO_two_fifths_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hε

/-- Uniform squarefree bound `|Q(x) - (6/π²) x| ≤ C_ε x^{2/5 + ε}` for `x ≥ 1`. -/
theorem exists_abs_squarefreeCount_sub_le_two_fifths {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |squarefreeCount x - 6 / Real.pi ^ 2 * x| ≤ C * x ^ ((2 / 5 : ℝ) + ε) :=
  MathPapers.MertensFareyLi.exists_abs_squarefreeCount_sub_le_two_fifths_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hε

/-- Franel's discrete `L²` Farey discrepancy bound `∑ δ_i² = O_ε(N^{-1 + ε})`. -/
theorem fareyL2Sum_isBigO {ε : ℝ} (hε : 0 < ε) :
    fareyL2Sum =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (-1 + ε) :=
  MathPapers.MertensFareyLi.fareyL2Sum_isBigO_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hε

/-- Landau's discrete `L¹` Farey discrepancy bound `∑ |δ_i| = O_ε(N^{1/2 + ε})`. -/
theorem fareyL1Sum_isBigO {ε : ℝ} (hε : 0 < ε) :
    fareyL1Sum =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 + ε) :=
  MathPapers.MertensFareyLi.fareyL1Sum_isBigO_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hε

/-- Continuous `L²` Farey discrepancy bound `∫₀¹ D_N(x)² dx = O_ε(N^{1 + ε})`. -/
theorem fareyContL2_isBigO {ε : ℝ} (hε : 0 < ε) :
    fareyContL2 =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 + ε) :=
  MathPapers.MertensFareyLi.fareyContL2_isBigO_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hε

/-- Continuous `L¹` Farey discrepancy bound `∫₀¹ |D_N(x)| dx = O_ε(N^{1/2 + ε})`. -/
theorem fareyContL1_isBigO {ε : ℝ} (hε : 0 < ε) :
    fareyContL1 =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 + ε) :=
  MathPapers.MertensFareyLi.fareyContL1_isBigO_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hε

/-- Strict positivity of all Li coefficients `λ_n > 0` for `n ≥ 1`. -/
theorem liCoeff_pos {n : ℕ} (hn : 1 ≤ n) : 0 < liCoeff n :=
  MathPapers.MertensFareyLi.liCoeff_pos_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hn

/-- Nonnegativity of all Li coefficients `λ_n ≥ 0` for `n ∈ ℕ`. -/
theorem liCoeff_nonneg (n : ℕ) : 0 ≤ liCoeff n :=
  MathPapers.MertensFareyLi.liCoeff_nonneg_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero n

/-- Global lower boundedness of the sequence `(λ_n)_{n ∈ ℕ}`. -/
theorem bddBelow_liCoeff : BddBelow (Set.range fun n : ℕ ↦ liCoeff n) :=
  MathPapers.MertensFareyLi.riemannHypothesis_iff_bddBelow_liCoeff.mp
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero

end MathPapers.MertensFareyLi.Unconditional
