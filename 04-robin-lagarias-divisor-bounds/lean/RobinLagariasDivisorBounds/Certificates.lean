module

public import RobinLagariasDivisorBounds.CertArith
public import RobinLagariasDivisorBounds.CertLagarias
public import RobinLagariasDivisorBounds.CertRegime01
public import RobinLagariasDivisorBounds.CertRegime2

/-!
# Verified Pure-`Nat` Kernel Certificates for Regimes 0–2 and Lagarias $2 \le n \le 5040$

Umbrella re-exporting:
- `CertArith`: pure-`Nat` $10^{12}$-scaled log bounds, `runRange`, fast primality, `expLb1T`, `sigma1Fast`.
- `CertRegime01`: unconditional Regime 0 (`q = 13`) and Regime 1 (`17 ≤ q ≤ 100,000`) certificates.
- `CertRegime2`: RH-conditional Regime 2 (`100,000 ≤ q ≤ 200,000,000`) certificate.
- `CertLagarias`: unconditional small-`n` Lagarias (`2 ≤ n ≤ 5040`) certificate.
-/
