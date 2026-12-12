import EulerIdonealNumbers.Core
import EulerIdonealNumbers.Theta
import EulerIdonealNumbers.Comparison
import EulerIdonealNumbers.Unconditional

/-!
# Euler's 65 idoneal numbers

`Core` proves completeness under Dirichlet GRH using the Picard criterion,
a kernel-checked sieve below 34⁴ and a lower bound for the weight of split primes.
The separate `Theta` argument proves the sharp upper bound from the comparison
of the ramified ideal sum with the central value under Dirichlet GRH.
`Unconditional` supplies PaperLib's Dirichlet GRH pillar.
-/
