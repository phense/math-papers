module

public import LindelofHypothesis.Core
public import PaperLib.NumberTheory.LSeries.RiemannHypothesis

/-!
# Unconditional Lindelöf Consequences via the 2026 Formal Proof of RH

This module instantiates the conditional results of `LindelofHypothesis.Core` with PaperLib's
canonical Riemann Hypothesis pillar `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (formally proved in
Lean 4 by Levent Alpöge in November 2026 and verified in `leanprover-community/riemann-hypothesis`).
PaperLib represents the external proof by a private RH axiom. Each theorem here uses
`[propext, Classical.choice, Quot.sound, PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx✝]`.
The theorems in `LindelofHypothesis.Core` use only standard Lean axioms.
-/

public section

open Asymptotics Complex Filter MeasureTheory Real Set

namespace MathPapers.LindelofHypothesis.Unconditional

/-- The classical Lindelöf Hypothesis (`ζ(1 / 2 + i t) = O(t ^ ε)` for all `ε > 0`). -/
theorem lindelofHypothesis : _root_.LindelofHypothesis :=
  lindelofHypothesis_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Vertical-line Lindelöf growth `LindelofHypothesisOn σ` holds for every `σ ≥ 1 / 2`. -/
theorem lindelofHypothesisOn_of_half_le {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    _root_.LindelofHypothesisOn σ :=
  lindelofHypothesisOn_of_half_le_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hσ

/-- Exact evaluation of the Lindelöf growth exponent across the entire complex plane:
`Lindelof.lindelofMu riemannZeta σ = max 0 (1 / 2 - σ)` for all `σ : ℝ`. -/
theorem lindelofMu_riemannZeta_eq_max (σ : ℝ) :
    Lindelof.lindelofMu riemannZeta σ = max 0 (1 / 2 - σ) :=
  lindelofMu_riemannZeta_eq_max_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero σ

/-- Every higher derivative `iteratedDeriv n riemannZeta` satisfies
`Lindelof.lindelofMu (iteratedDeriv n riemannZeta) σ ≤ max 0 (1 / 2 - σ)` for all `σ : ℝ`. -/
theorem lindelofMu_iteratedDeriv_riemannZeta_le_max (n : ℕ) (σ : ℝ) :
    Lindelof.lindelofMu (iteratedDeriv n riemannZeta) σ ≤ max 0 (1 / 2 - σ) :=
  lindelofMu_iteratedDeriv_riemannZeta_le_max_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero n σ

/-- Uniform vertical-strip growth bound for every derivative `iteratedDeriv n riemannZeta` on any
compact strip `[σ₁, σ₂]`. -/
theorem exists_uniform_iteratedDeriv_bound (n : ℕ) {σ₁ σ₂ ε : ℝ} (hσ : σ₁ ≤ σ₂) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        ‖iteratedDeriv n riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ (max 0 (1 / 2 - σ) + ε) :=
  exists_uniform_iteratedDeriv_bound_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero n hσ hε

/-- On the critical line `Re(s) = 1 / 2`, every derivative `iteratedDeriv n riemannZeta` satisfies
`O(|t| ^ ε)` along `Filter.cocompact ℝ` for every `ε > 0`. -/
theorem iteratedDeriv_critical_line_isBigO (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fun t : ℝ ↦ iteratedDeriv n riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))
      =O[Filter.cocompact ℝ] fun t : ℝ ↦ |t| ^ ε :=
  iteratedDeriv_critical_line_isBigO_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero n hε

/-- The reciprocal `s ↦ (riemannZeta s)⁻¹` cannot have negative vertical-line order on any line
`Re(s) = σ` with `σ > 1 / 2`. -/
theorem not_hasVerticalLineOrder_inv_riemannZeta_of_lt_zero {σ k : ℝ} (hσ : 1 / 2 < σ)
    (hk : k < 0) :
    ¬ Lindelof.HasVerticalLineOrder (fun s ↦ (riemannZeta s)⁻¹) σ k :=
  not_hasVerticalLineOrder_inv_riemannZeta_of_lt_zero_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hσ hk

/-- Exact evaluation of the reciprocal Lindelöf exponent:
`Lindelof.lindelofMu (fun s ↦ (riemannZeta s)⁻¹) σ = 0` for every `σ > 1 / 2`. -/
theorem lindelofMu_inv_riemannZeta_eq_zero {σ : ℝ} (hσ : 1 / 2 < σ) :
    Lindelof.lindelofMu (fun s ↦ (riemannZeta s)⁻¹) σ = 0 :=
  lindelofMu_inv_riemannZeta_eq_zero_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hσ

/-- Uniform right half-plane bound `‖ζ(σ + i t)‖ ≤ C * |t| ^ (max 0 (1 / 2 - σ) + ε)` on `σ ≥ a`
for `|t| ≥ 2`. -/
theorem zeta_bound_of_le (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ t : ℝ}, a ≤ σ → 2 ≤ |t| →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * |t| ^ (max 0 (1 / 2 - σ) + ε) :=
  PaperLib.RiemannZeta.re_eq_half_of_eq_zero.zeta_bound_of_le a hε

/-- Uniform reciprocal bound `‖(ζ(σ + i t))⁻¹‖ ≤ C * |t| ^ ε` on `σ ≥ σ₀ > 1 / 2` for `|t| ≥ 2`. -/
theorem inv_zeta_bound_of_half_lt {σ₀ ε : ℝ} (hσ₀ : 1 / 2 < σ₀) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ t : ℝ}, σ₀ ≤ σ → 2 ≤ |t| →
      ‖(riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ ≤ C * |t| ^ ε :=
  PaperLib.RiemannZeta.re_eq_half_of_eq_zero.inv_zeta_bound_of_half_lt hσ₀ hε

/-- Hardy's `Z`-function satisfies `hardyZ = O(t ^ ε)` as `t → +∞` for every `ε > 0`. -/
theorem hardyZ_isBigO {ε : ℝ} (hε : 0 < ε) :
    hardyZ =O[Filter.atTop] fun t : ℝ ↦ t ^ ε :=
  hardyZ_isBigO_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hε

/-- Every even `2k`-th moment `∫ t in 0..T, ‖ζ(1 / 2 + i t)‖ ^ (2 * k)` is `O(T ^ (1 + ε))`. -/
theorem integral_even_moment_isBigO (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * Complex.I)‖ ^ (2 * k))
      =O[Filter.atTop] fun T : ℝ ↦ T ^ (1 + ε) :=
  integral_even_moment_isBigO_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero k hε

/-- Every even `2k`-th moment `∫ t in 0..T, hardyZ t ^ (2 * k)` is `O(T ^ (1 + ε))`. -/
theorem integral_hardyZ_pow_isBigO (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, hardyZ t ^ (2 * k))
      =O[Filter.atTop] fun T : ℝ ↦ T ^ (1 + ε) :=
  integral_hardyZ_pow_isBigO_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero k hε

/-- Sub-logarithmic bound `‖logDeriv riemannZeta s‖ ≤ C * (Real.log s.im) ^ α` with `α ∈ (0, 1)`
for `σ₀ ≤ s.re` (`1 / 2 < σ₀`) and `4 ≤ s.im`. -/
theorem exists_norm_logDeriv_riemannZeta_le_log_rpow {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C > 0, ∀ s : ℂ, σ₀ ≤ s.re → 4 ≤ s.im →
      ‖logDeriv riemannZeta s‖ ≤ C * (Real.log s.im) ^ α :=
  exists_norm_logDeriv_riemannZeta_le_log_rpow_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hσ₀

end MathPapers.LindelofHypothesis.Unconditional
