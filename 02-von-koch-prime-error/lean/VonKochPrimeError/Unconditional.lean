module

public import VonKochPrimeError.Core
public import PaperLib.NumberTheory.LSeries.RiemannHypothesis

/-!
# Unconditional Prime-Counting Error Bounds via the 2026 Formal Proof of RH

This module instantiates the conditional results of `VonKochPrimeError.Core` with PaperLib's
canonical Riemann Hypothesis pillar `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (formally proved in
Lean 4 by Levent Alpöge in November 2026 and verified in `leanprover-community/riemann-hypothesis`).
PaperLib represents the external proof by a private RH axiom. Each theorem here uses
`[propext, Classical.choice, Quot.sound, PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx✝]`.
The theorems in `VonKochPrimeError.Core` use only standard Lean axioms.
-/

public section

open Asymptotics Filter MeasureTheory Real

namespace MathPapers.VonKochPrimeError.Unconditional

/-- Unconditional Schoenfeld bound with explicit secondary saving for `Chebyshev.psi` at all
`x ≥ exp 400`. -/
theorem abs_psi_sub_self_lt_schoenfeld_with_saving {x : ℝ} (hx : Real.exp 400 ≤ x) :
    |Chebyshev.psi x - x| <
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) - (1 / 8 : ℝ) * Real.sqrt x * Real.log x :=
  MathPapers.VonKochPrimeError.abs_psi_sub_self_lt_schoenfeld_with_saving_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hx

/-- Unconditional Schoenfeld bound with explicit secondary saving for `Chebyshev.theta` at all
`x ≥ exp 400`. -/
theorem abs_theta_sub_self_lt_schoenfeld_with_saving {x : ℝ} (hx : Real.exp 400 ≤ x) :
    |Chebyshev.theta x - x| <
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) - (1 / 8 : ℝ) * Real.sqrt x * Real.log x :=
  MathPapers.VonKochPrimeError.abs_theta_sub_self_lt_schoenfeld_with_saving_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hx

/-- Unconditional sharp Schoenfeld bound `|ψ(x) - x| < √x (log x)^2 / (8π)` for `x ≥ exp 400`. -/
theorem abs_psi_sub_self_lt_sqrt_mul_log_sq_div_eight_pi {x : ℝ} (hx : Real.exp 400 ≤ x) :
    |Chebyshev.psi x - x| < Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) :=
  MathPapers.VonKochPrimeError.abs_psi_sub_self_lt_sqrt_mul_log_sq_div_eight_pi_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hx

/-- Unconditional sharp Schoenfeld bound `|θ(x) - x| < √x (log x)^2 / (8π)` for `x ≥ exp 400`. -/
theorem abs_theta_sub_self_lt_sqrt_mul_log_sq_div_eight_pi {x : ℝ} (hx : Real.exp 400 ≤ x) :
    |Chebyshev.theta x - x| < Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) :=
  MathPapers.VonKochPrimeError.abs_theta_sub_self_lt_sqrt_mul_log_sq_div_eight_pi_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hx

/-- Unconditional sharp Schoenfeld bound for `π(⌊x⌋₊) - Li(x)`. -/
theorem exists_abs_primeCounting_sub_logIntegral_lt_sqrt_mul_log_div_eight_pi :
    ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ < x →
      |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| <
        Real.sqrt x * Real.log x / (8 * Real.pi) :=
  MathPapers.VonKochPrimeError.exists_abs_primeCounting_sub_logIntegral_lt_sqrt_mul_log_div_eight_pi_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Unconditional sharp Schoenfeld bound for `π(⌊x⌋₊) - li(x)`. -/
theorem exists_abs_primeCounting_sub_pvLogIntegral_lt_sqrt_mul_log_div_eight_pi :
    ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ < x →
      |((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x)| <
        Real.sqrt x * Real.log x / (8 * Real.pi) :=
  MathPapers.VonKochPrimeError.exists_abs_primeCounting_sub_pvLogIntegral_lt_sqrt_mul_log_div_eight_pi_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Unconditional `ε`-power error bound for `Chebyshev.psi` on `(1, ∞)`. -/
theorem exists_abs_psi_sub_self_lt_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x →
      |Chebyshev.psi x - x| < C * x ^ ((1 / 2 : ℝ) + ε) :=
  riemannHypothesis_iff_forall_abs_psi_sub_lt_rpow.mp
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero ε hε

/-- Unconditional `ε`-power error bound for `Chebyshev.theta` on `(1, ∞)`. -/
theorem exists_abs_theta_sub_self_lt_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x →
      |Chebyshev.theta x - x| < C * x ^ ((1 / 2 : ℝ) + ε) :=
  PaperLib.Chebyshev.riemannHypothesis_iff_forall_abs_theta_sub_lt_rpow.mp
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero ε hε

/-- Unconditional `ε`-power error bound for `π(⌊x⌋₊) - Li(x)` on `[2, ∞)`. -/
theorem exists_abs_primeCounting_sub_logIntegral_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| ≤ C * x ^ ((1 / 2 : ℝ) + ε) :=
  riemannHypothesis_iff_forall_abs_primeCounting_sub_logIntegral_le_rpow.mp
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero ε hε

/-- Unconditional `ε`-power error bound for `π(⌊x⌋₊) - li(x)` on `[2, ∞)`. -/
theorem exists_abs_primeCounting_sub_pvLogIntegral_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x)| ≤ C * x ^ ((1 / 2 : ℝ) + ε) :=
  riemannHypothesis_iff_forall_abs_primeCounting_sub_pvLogIntegral_le_rpow.mp
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero ε hε

/-- Unconditional von Koch asymptotic error bound for `Chebyshev.psi`. -/
theorem isBigO_psi_sub_self :
    (fun x : ℝ ↦ Chebyshev.psi x - x) =O[atTop] fun x : ℝ ↦ Real.sqrt x * (Real.log x) ^ 2 :=
  isBigO_psi_sub_self_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Unconditional von Koch asymptotic error bound for `Chebyshev.theta`. -/
theorem isBigO_theta_sub_self :
    (fun x : ℝ ↦ Chebyshev.theta x - x) =O[atTop] fun x : ℝ ↦ Real.sqrt x * (Real.log x) ^ 2 :=
  isBigO_theta_sub_self_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Unconditional von Koch asymptotic error bound for `π(⌊x⌋₊) - Li(x)`. -/
theorem isBigO_primeCounting_sub_logIntegral :
    (fun x : ℝ ↦ (⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x) =O[atTop]
      fun x : ℝ ↦ Real.sqrt x * Real.log x :=
  isBigO_primeCounting_sub_logIntegral_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Unconditional von Koch asymptotic error bound for `π(⌊x⌋₊) - li(x)`. -/
theorem isBigO_primeCounting_sub_pvLogIntegral :
    (fun x : ℝ ↦ (⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x) =O[atTop]
      fun x : ℝ ↦ Real.sqrt x * Real.log x :=
  isBigO_primeCounting_sub_pvLogIntegral_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

end MathPapers.VonKochPrimeError.Unconditional
