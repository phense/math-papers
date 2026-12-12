import EulerIdonealNumbers.Core
import EulerIdonealNumbers.CentralList
import EulerIdonealNumbers.QuasiList
import EulerIdonealNumbers.Exceptional
import EulerIdonealNumbers.Comparison
import EulerIdonealNumbers.Unconditional

/-!
# Euler's 65 idoneal numbers

`Core` proves completeness under Dirichlet GRH using the Picard criterion,
a kernel-checked sieve below 34⁴ and a lower bound for the weight of split primes.
`Results` proves sharp bounds from quadratic L-values, including the comparison
with the ramified ideal sum. `CentralList` then needs only the list check through 1848.
`QuasiList` requires only a real zero-free interval above 11/12 and uses the same sieve.
`Exceptional` bounds the distance to one of a zero forced by a small class number.
`Unconditional` supplies PaperLib's Dirichlet GRH pillar.
-/
