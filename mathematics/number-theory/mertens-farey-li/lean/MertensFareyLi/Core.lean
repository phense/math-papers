module

public import Mathlib.Tactic.TFAE
public import MertensFareyLi.MertensBounds
public import MertensFareyLi.FareyFranelLandau
public import MertensFareyLi.LiCriterion

import PaperLib.NumberTheory.MoebiusAsymptotics.LittlewoodRH

/-!
# Mertens Function, Farey Sequences, and Li's Criterion (Core)

This module collects and re-exports the complete standard-axiom formalization across:
- `MertensFareyLi.MertensBounds`: Abel-summation equivalences for `moebiusRecipPartialSum`,
  the exact ordinary convergence abscissa `1 / 2` of `L(μ, s)`, the unconditional squarefree
  counting bound `|Q(x) - (6/π²)x| ≤ 3√x`, and the conditional Axer / hyperbola bound
  `Q(x) - (6/π²)x = O_ε(x^{2/5 + ε})`;
- `MertensFareyLi.FareyFranelLandau`: Franel's `L²` identity, Landau's `L¹` inequality,
  the continuous second moment and Mertens bound, an obstruction to sublinear uniform bounds,
  and all four bidirectional RH equivalences;
- `MertensFareyLi.LiCriterion`: absolute summability and symmetric truncations of Li's
  coefficients `liCoeff n`, exact `λ₁ = τ/2 > 0`, Keiper–Li generating-function power series,
  strict positivity `λₙ > 0` under RH, and Bombieri–Lagarias simultaneous box-pigeonhole
  unboundedness below under `¬ RiemannHypothesis`.

It concludes with `MathPapers.MertensFareyLi.riemannHypothesis_tfae`, a 12-way equivalence tying
all four strands directly to `RiemannHypothesis` using strictly Lean's standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

public section

open Filter
open scoped Asymptotics
open PaperLib.ArithmeticFunction

namespace MathPapers.MertensFareyLi

/-- **Twelve-way characterization of the Riemann Hypothesis**: combines `RiemannHypothesis`,
Littlewood's Mertens bound `M(x) = O_ε(x^{1/2 + ε})`, the reciprocal Möbius partial-sum bound
`∑_{n≤N} μ(n)/n = O_ε(N^{-1/2 + ε})`, exact convergence abscissa `1/2` of `L(μ, s)` and
ordinary convergence on `Re(s) > 1/2`, the discrete and continuous Franel–Landau–Mikolás `L²`
and `L¹` Farey discrepancy bounds, and Li's nonnegativity, strict positivity, and bounded-below
criteria. -/
theorem riemannHypothesis_tfae :
    List.TFAE
      [ RiemannHypothesis
      , ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
          |PaperLib.ArithmeticFunction.mertens x| ≤ C * x ^ (1 / 2 + ε)
      , ∀ ε : ℝ, 0 < ε →
          ArithmeticFunction.moebiusRecipPartialSum =O[atTop]
            fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ) + ε)
      , TauCeti.LSeries.abscissaOfConv (fun n ↦ (ArithmeticFunction.moebius n : ℂ)) =
          ((1 / 2 : ℝ) : EReal)
      , ∀ s : ℂ, 1 / 2 < s.re →
          TauCeti.LSeriesConverges (fun n ↦ (ArithmeticFunction.moebius n : ℂ)) s
      , ∀ ε : ℝ, 0 < ε → fareyL2Sum =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (-1 + ε)
      , ∀ ε : ℝ, 0 < ε → fareyL1Sum =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 + ε)
      , ∀ ε : ℝ, 0 < ε → fareyContL2 =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 + ε)
      , ∀ ε : ℝ, 0 < ε → fareyContL1 =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 + ε)
      , ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeff n
      , ∀ n : ℕ, 1 ≤ n → 0 < liCoeff n
      , BddBelow (Set.range fun n : ℕ ↦ liCoeff n)
      ] := by
  tfae_have 1 ↔ 2 := _root_.ArithmeticFunction.riemannHypothesis_iff_norm_mertens_le
  tfae_have 1 ↔ 3 := riemannHypothesis_iff_moebiusRecipPartialSum_isBigO
  tfae_have 1 ↔ 4 := riemannHypothesis_iff_abscissaOfConv_moebius_eq_half
  tfae_have 1 ↔ 5 := riemannHypothesis_iff_forall_LSeriesConverges_moebius
  tfae_have 1 ↔ 6 := riemannHypothesis_iff_fareyL2Sum_isBigO
  tfae_have 1 ↔ 7 := riemannHypothesis_iff_fareyL1Sum_isBigO
  tfae_have 1 ↔ 8 := riemannHypothesis_iff_fareyContL2_isBigO
  tfae_have 1 ↔ 9 := riemannHypothesis_iff_fareyContL1_isBigO
  tfae_have 1 ↔ 10 := riemannHypothesis_iff_forall_liCoeff_nonneg
  tfae_have 1 ↔ 11 := riemannHypothesis_iff_forall_liCoeff_pos
  tfae_have 1 ↔ 12 := riemannHypothesis_iff_bddBelow_liCoeff
  tfae_finish

end MathPapers.MertensFareyLi
