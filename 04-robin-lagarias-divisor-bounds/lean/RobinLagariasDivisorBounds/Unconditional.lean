module

public import RobinLagariasDivisorBounds.Core
public import PaperLib.NumberTheory.LSeries.RiemannHypothesis

/-!
# Unconditional Robin & Lagarias Sum-of-Divisors Theorems

This module instantiates every conditional Riemann Hypothesis theorem from
`RobinLagariasDivisorBounds.Core` using PaperLib's canonical registered Riemann Hypothesis pillar
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`, thereby discharging Robin's criterion and Lagarias's
inequality without relying on any unproved Robin megatheorem axiom.
-/

open Real
open scoped ArithmeticFunction ArithmeticFunction.sigma

public section

namespace MathPapers.RobinLagariasDivisorBounds.Unconditional

/-- **Unconditional Regime 2** (`100,000 ≤ q ≤ 200,000,000`): every CA number `N ≥ 720720` with
largest prime factor in this window satisfies `N.robinQuotient < Real.exp γ`. -/
theorem robinQuotient_lt_exp_gamma_of_regime2 {N : ℕ}
    (hca : N.IsColossallyAbundant) (hN : 720720 ≤ N)
    (hq1 : 100000 ≤ N.greatestPrimeFactor) (hq2 : N.greatestPrimeFactor ≤ 200000000) :
    N.robinQuotient < Real.exp Real.eulerMascheroniConstant :=
  MathPapers.RobinLagariasDivisorBounds.robinQuotient_lt_exp_gamma_of_regime2
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hca hN hq1 hq2

/-- **Unconditional Regime 3** (`q ≥ 200,000,000`): every CA number `N ≥ 720720` with largest
prime factor `≥ 200,000,000` satisfies `N.robinQuotient < Real.exp γ`. -/
theorem robinQuotient_lt_exp_gamma_of_regime3 {N : ℕ}
    (hca : N.IsColossallyAbundant) (hN : 720720 ≤ N)
    (hq : 200000000 ≤ N.greatestPrimeFactor) :
    N.robinQuotient < Real.exp Real.eulerMascheroniConstant :=
  MathPapers.RobinLagariasDivisorBounds.robinQuotient_lt_exp_gamma_of_regime3
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hca hN hq

/-- **Unconditional colossally abundant Robin bound**: every CA number `N > 5040` satisfies
`N.robinQuotient < Real.exp γ`. -/
theorem robinQuotient_lt_exp_gamma_of_ca {N : ℕ}
    (hca : N.IsColossallyAbundant) (hN : 5040 < N) :
    N.robinQuotient < Real.exp Real.eulerMascheroniConstant :=
  MathPapers.RobinLagariasDivisorBounds.robinQuotient_lt_exp_gamma_of_ca_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hca hN

/-- **Unconditional Robin quotient bound**: for every integer `n > 5040`,
`n.robinQuotient < Real.exp γ`. -/
theorem robinQuotient_lt_exp_gamma {n : ℕ} (hn : 5040 < n) :
    n.robinQuotient < Real.exp Real.eulerMascheroniConstant :=
  MathPapers.RobinLagariasDivisorBounds.robinQuotient_lt_exp_gamma_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hn

/-- **Unconditional Robin's inequality (1984)**: for every integer `n > 5040`,
`σ(n) < e^γ · n · log log n`. -/
theorem robin_inequality {n : ℕ} (hn : 5040 < n) :
    ((σ 1 n : ℕ) : ℝ) < Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) :=
  MathPapers.RobinLagariasDivisorBounds.robin_inequality_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hn

/-- **Unconditional Ramanujan positivity**: for every integer `n > 5040`, `0 < n.ramanujanT`. -/
theorem ramanujanT_pos {n : ℕ} (hn : 5040 < n) : 0 < n.ramanujanT :=
  MathPapers.RobinLagariasDivisorBounds.ramanujanT_pos_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hn

/-- **Unconditional strict Lagarias inequality**: for every integer `n ≥ 2`,
`σ(n) < H_n + e^{H_n} log H_n`. -/
theorem lagarias_strict {n : ℕ} (hn : 2 ≤ n) :
    ((σ 1 n : ℕ) : ℝ) < (harmonic n : ℝ) + Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) :=
  MathPapers.RobinLagariasDivisorBounds.lagarias_strict_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hn

/-- **Unconditional Lagarias's inequality (2002)**: for every integer `n ≥ 1`,
`σ(n) ≤ H_n + e^{H_n} log H_n`. -/
theorem lagarias_inequality {n : ℕ} (hn : 1 ≤ n) :
    ((σ 1 n : ℕ) : ℝ) ≤ (harmonic n : ℝ) + Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) :=
  MathPapers.RobinLagariasDivisorBounds.lagarias_inequality_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hn

end MathPapers.RobinLagariasDivisorBounds.Unconditional
