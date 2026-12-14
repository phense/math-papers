module

public import VonKochPrimeError.Core
public import VonKochPrimeError.PrimeTests

/-!
# Consequences of a two-point average of prime sums

Use the verified prime test for dilations 1 and 2 in each application of the conditional core.
-/

public section

open Asymptotics Filter MeasureTheory Real

namespace MathPapers.VonKochPrimeError.Unconditional

theorem signed_transfer {x c : ℝ} (hx : exp 80 ≤ x) (hc : |c| ≤ 2) :
    -(25/4) * (√x / log x ^ 2) < defect x - c ∧ defect x - c < -(√x / log x ^ 2) :=
  MathPapers.VonKochPrimeError.signed_transfer
    rh_from_prime_sums hx hc

theorem adaptive_bound {x c : ℝ} (hx : exp 80 ≤ x) (hc : |c| ≤ 2) :
    let B := √x * envelope (log x)
    |Chebyshev.psi x - x| < B ∧ |Chebyshev.theta x - x| < B ∧
    |(⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x - c| * log x < B :=
  MathPapers.VonKochPrimeError.adaptive_bound
    rh_from_prime_sums hx hc

theorem common_saving {x c : ℝ} (hx : exp 120 ≤ x) (hc : |c| ≤ 2) :
    let B := √x * (log x ^ 2 / (8 * π) - log x / 8)
    |Chebyshev.psi x - x| < B ∧ |Chebyshev.theta x - x| < B ∧
    |(⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x - c| * log x < B :=
  MathPapers.VonKochPrimeError.common_saving
    rh_from_prime_sums hx hc

theorem strong_saving {x c : ℝ} (hx : exp 400 ≤ x) (hc : |c| ≤ 2) :
    let B := √x * (log x ^ 2 / (8 * π) - 17/40 * log x)
    |Chebyshev.psi x - x| < B ∧ |Chebyshev.theta x - x| < B ∧
    |(⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x - c| * log x < B :=
  MathPapers.VonKochPrimeError.strong_saving
    rh_from_prime_sums hx hc

theorem arbitrary_saving (C : ℝ) {x c : ℝ}
    (hx : exp (exp (13 * (|C| + 1) + 4)) ≤ x) (hc : |c| ≤ 2) :
    let B := √x * (log x ^ 2 / (8 * π) - C * log x)
    |Chebyshev.psi x - x| < B ∧ |Chebyshev.theta x - x| < B ∧
    |(⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x - c| * log x < B :=
  MathPapers.VonKochPrimeError.arbitrary_saving
    rh_from_prime_sums C hx hc

theorem prime_saving {x c : ℝ} (hx : exp 120 ≤ x) (hc : |c| ≤ 2) :
    |(⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x - c| <
      √x * (log x / (8 * π) - 1/8) :=
  MathPapers.VonKochPrimeError.prime_saving
    rh_from_prime_sums hx hc

/-- Unconditional Schoenfeld bound with explicit secondary saving for `Chebyshev.psi` at all
`x ≥ exp 400`. -/
theorem abs_psi_sub_self_lt_schoenfeld_with_saving {x : ℝ} (hx : Real.exp 400 ≤ x) :
    |Chebyshev.psi x - x| <
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) - (1 / 8 : ℝ) * Real.sqrt x * Real.log x :=
  MathPapers.VonKochPrimeError.abs_psi_sub_self_lt_schoenfeld_with_saving_of_rh
    rh_from_prime_sums hx

/-- Unconditional Schoenfeld bound with explicit secondary saving for `Chebyshev.theta` at all
`x ≥ exp 400`. -/
theorem abs_theta_sub_self_lt_schoenfeld_with_saving {x : ℝ} (hx : Real.exp 400 ≤ x) :
    |Chebyshev.theta x - x| <
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) - (1 / 8 : ℝ) * Real.sqrt x * Real.log x :=
  MathPapers.VonKochPrimeError.abs_theta_sub_self_lt_schoenfeld_with_saving_of_rh
    rh_from_prime_sums hx

/-- Unconditional Schoenfeld bound `|ψ(x) - x| < √x (log x)^2 / (8π)` for `x ≥ exp 400`. -/
theorem abs_psi_sub_self_lt_sqrt_mul_log_sq_div_eight_pi {x : ℝ} (hx : Real.exp 400 ≤ x) :
    |Chebyshev.psi x - x| < Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) :=
  MathPapers.VonKochPrimeError.abs_psi_sub_self_lt_sqrt_mul_log_sq_div_eight_pi_of_rh
    rh_from_prime_sums hx

/-- Unconditional Schoenfeld bound `|θ(x) - x| < √x (log x)^2 / (8π)` for `x ≥ exp 400`. -/
theorem abs_theta_sub_self_lt_sqrt_mul_log_sq_div_eight_pi {x : ℝ} (hx : Real.exp 400 ≤ x) :
    |Chebyshev.theta x - x| < Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) :=
  MathPapers.VonKochPrimeError.abs_theta_sub_self_lt_sqrt_mul_log_sq_div_eight_pi_of_rh
    rh_from_prime_sums hx

/-- Unconditional Schoenfeld bound for `π(⌊x⌋₊) - Li(x)`. -/
theorem exists_abs_primeCounting_sub_logIntegral_lt_sqrt_mul_log_div_eight_pi :
    ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ < x →
      |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| <
        Real.sqrt x * Real.log x / (8 * Real.pi) :=
  MathPapers.VonKochPrimeError.exists_abs_primeCounting_sub_logIntegral_lt_sqrt_mul_log_div_eight_pi_of_rh
    rh_from_prime_sums

/-- Unconditional Schoenfeld bound for `π(⌊x⌋₊) - li(x)`. -/
theorem exists_abs_primeCounting_sub_pvLogIntegral_lt_sqrt_mul_log_div_eight_pi :
    ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ < x →
      |((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x)| <
        Real.sqrt x * Real.log x / (8 * Real.pi) :=
  MathPapers.VonKochPrimeError.exists_abs_primeCounting_sub_pvLogIntegral_lt_sqrt_mul_log_div_eight_pi_of_rh
    rh_from_prime_sums

/-- Unconditional `ε`-power error bound for `Chebyshev.psi` on `(1, ∞)`. -/
theorem exists_abs_psi_sub_self_lt_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x →
      |Chebyshev.psi x - x| < C * x ^ ((1 / 2 : ℝ) + ε) :=
  riemannHypothesis_iff_forall_abs_psi_sub_lt_rpow.mp
    rh_from_prime_sums ε hε

/-- Unconditional `ε`-power error bound for `Chebyshev.theta` on `(1, ∞)`. -/
theorem exists_abs_theta_sub_self_lt_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x →
      |Chebyshev.theta x - x| < C * x ^ ((1 / 2 : ℝ) + ε) :=
  PaperLib.Chebyshev.riemannHypothesis_iff_forall_abs_theta_sub_lt_rpow.mp
    rh_from_prime_sums ε hε

/-- Unconditional `ε`-power error bound for `π(⌊x⌋₊) - Li(x)` on `[2, ∞)`. -/
theorem exists_abs_primeCounting_sub_logIntegral_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| ≤ C * x ^ ((1 / 2 : ℝ) + ε) :=
  riemannHypothesis_iff_forall_abs_primeCounting_sub_logIntegral_le_rpow.mp
    rh_from_prime_sums ε hε

/-- Unconditional `ε`-power error bound for `π(⌊x⌋₊) - li(x)` on `[2, ∞)`. -/
theorem exists_abs_primeCounting_sub_pvLogIntegral_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x)| ≤ C * x ^ ((1 / 2 : ℝ) + ε) :=
  riemannHypothesis_iff_forall_abs_primeCounting_sub_pvLogIntegral_le_rpow.mp
    rh_from_prime_sums ε hε

/-- Unconditional von Koch asymptotic error bound for `Chebyshev.psi`. -/
theorem isBigO_psi_sub_self :
    (fun x : ℝ ↦ Chebyshev.psi x - x) =O[atTop] fun x : ℝ ↦ Real.sqrt x * (Real.log x) ^ 2 :=
  isBigO_psi_sub_self_of_rh rh_from_prime_sums

/-- Unconditional von Koch asymptotic error bound for `Chebyshev.theta`. -/
theorem isBigO_theta_sub_self :
    (fun x : ℝ ↦ Chebyshev.theta x - x) =O[atTop] fun x : ℝ ↦ Real.sqrt x * (Real.log x) ^ 2 :=
  isBigO_theta_sub_self_of_rh rh_from_prime_sums

/-- Unconditional von Koch asymptotic error bound for `π(⌊x⌋₊) - Li(x)`. -/
theorem isBigO_primeCounting_sub_logIntegral :
    (fun x : ℝ ↦ (⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x) =O[atTop]
      fun x : ℝ ↦ Real.sqrt x * Real.log x :=
  isBigO_primeCounting_sub_logIntegral_of_rh rh_from_prime_sums

/-- Unconditional von Koch asymptotic error bound for `π(⌊x⌋₊) - li(x)`. -/
theorem isBigO_primeCounting_sub_pvLogIntegral :
    (fun x : ℝ ↦ (⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x) =O[atTop]
      fun x : ℝ ↦ Real.sqrt x * Real.log x :=
  isBigO_primeCounting_sub_pvLogIntegral_of_rh rh_from_prime_sums

end MathPapers.VonKochPrimeError.Unconditional
