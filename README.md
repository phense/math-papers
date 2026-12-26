# Math Papers

Mathematical preprints and their Lean 4 proofs by Peter Hense.

## 01 · [Proof of the Lindelöf hypothesis](01-lindelof-hypothesis/)

The paper proves that the Riemann zeta function grows more slowly than every positive power of $t$ on the critical line as $t\to\infty$. The proof uses averaged prime sums and [OpenAI's comparison theorems](01-lindelof-hypothesis/lean/vendor/openai-math/NOTICE.md).

[PDF](01-lindelof-hypothesis/paper/lindelof-hypothesis.pdf) · [Read online](01-lindelof-hypothesis/paper/lindelof-hypothesis.md) · [Lean proof](01-lindelof-hypothesis/lean/LindelofHypothesis/LindelofProof.lean) · [Verification guide](01-lindelof-hypothesis/README.md#verify-the-proof) · [aiXiv](https://aixiv.online/abs/2612.10752)

## 02 · [The prime number theorem via averaged prime sums](02-von-koch-prime-error/)

For any fixed $a>0$, one inequality for a finite sum over primes up to $n^a$, tested at all sufficiently large integers $n$, characterizes the von Koch bound $\pi(x)-\mathrm{Li}(x)=O(\sqrt{x}\log x)$. Three consecutive square samples of the same sum determine the order of the pointwise prime error. The proof uses the [comparison over the rationals from Paper 01](01-lindelof-hypothesis/lean/LindelofHypothesis/ArithmeticAverage.lean).

[PDF](02-von-koch-prime-error/paper/von-koch-prime-error.pdf) · [Read online](02-von-koch-prime-error/paper/von-koch-prime-error.md) · [Lean proof](02-von-koch-prime-error/lean/VonKochPrimeError.lean) · [Verification guide](02-von-koch-prime-error/README.md#verify-the-proof) · [aiXiv (Zenodo import)](https://aixiv.online/abs/2612.05067)

## 02a · [Optimal one-sided smoothing in the prime number theorem](02a-optimal-one-sided-smoothing/)

How much can a one-sided average reduce the cost of the explicit formula? The paper determines the unique optimal limiting density, gives a rational series for the minimum and shows how a change of shape improves the cost at order $1/\log x$.

[PDF](02a-optimal-one-sided-smoothing/paper/optimal-one-sided-smoothing.pdf) · [Read online](02a-optimal-one-sided-smoothing/paper/optimal-one-sided-smoothing.md) · [Lean proof](02a-optimal-one-sided-smoothing/lean/OneSidedSmoothing.lean) · [Verification guide](02a-optimal-one-sided-smoothing/README.md#verify-the-proof) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25232919) · [aiXiv](https://aixiv.online/abs/2612.10755)

## 02b · [Prime powers and the oscillatory structure of the Abel remainder](02b-signed-abel-remainder/)

The square-root and fourth-root oscillations of the Abel remainder come from the same zeta zeros. Their mixed third moment is positive even if their covariance vanishes. The paper determines the joint logarithmic distribution at every finite set of prime-power scales without assuming linear independence of the zero ordinates.

[PDF](02b-signed-abel-remainder/paper/signed-abel-remainder.pdf) · [Read online](02b-signed-abel-remainder/paper/signed-abel-remainder.md) · [Lean proof](02b-signed-abel-remainder/lean/SignedAbelRemainder.lean) · [Verification guide](02b-signed-abel-remainder/README.md#verify-the-proof) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25241774) · [aiXiv (Zenodo import)](https://aixiv.online/abs/2612.05852)

## [Distinct Prime Divisors of Normalized Cyclotomic Values at Two](cyclotomic-prime-divisors/)

For each of two classes of indices $m<X$, more than $X^{61/100}$ distinct normalized cyclotomic values at two have the required number of distinct prime divisors. The threshold is two divisors for $m\not\equiv4\pmod8$ and three for $m\equiv4\pmod8$. A second count restricts the odd part of the index to at most two prime factors.

[PDF](cyclotomic-prime-divisors/paper/cyclotomic-prime-divisors.pdf) · [Read online](cyclotomic-prime-divisors/paper/cyclotomic-prime-divisors.md) · [LaTeX sources](cyclotomic-prime-divisors/paper/latex/main.tex) · [Lean proof](cyclotomic-prime-divisors/lean/CyclotomicPrimeDivisors.lean) · [Verification guide](cyclotomic-prime-divisors/README.md#verify-the-proof) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25642792) · [aiXiv](https://aixiv.online/abs/2612.10758)

## [Small Prime Factors of Mersenne Numbers and the Order of Two](mersenne-factors-and-orders/)

The number of primes $p\le x$ for which $2^p-1$ has a prime divisor at most $p^{1+\epsilon}$ is $O(\epsilon\pi(x))$, uniformly for $x\ge2$ and $\epsilon\ge0$. The same sieve bounds the number of odd primes $q\le x$ for which the order of two is a prime power by $O(x/\log^2 x)$. The verification guide explains how to check the unconditional estimates in Lean 4.34.1 alongside the Lean 4.36.0 proofs.

[PDF](mersenne-factors-and-orders/paper/mersenne-factors-and-orders.pdf) · [Read online](mersenne-factors-and-orders/paper/mersenne-factors-and-orders.md) · [LaTeX sources](mersenne-factors-and-orders/paper/latex/main.tex) · [Lean proof](mersenne-factors-and-orders/lean/MersenneFactorsAndOrders.lean) · [Unconditional estimates](mersenne-factors-and-orders/lean/splitting/OrderEstimates.lean) · [Verification guide](mersenne-factors-and-orders/README.md#verify-the-proof) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25642794) · [aiXiv](https://aixiv.online/abs/2612.10761)

## [Pairwise Coprime Composites with Prescribed Leading and Trailing Binary Digits](prescribed-binary-digits/)

For every sufficiently large prime $p$, the construction gives a squarefree composite with $p$ binary digits and two long blocks of ones at the ends. Its prime factors are one modulo $2p$ and are disjoint across indices. The blocks have length proportional to $p$ for two or three factors and of order $p/\log p$ for a growing number of factors.

[PDF](prescribed-binary-digits/paper/prescribed-binary-digits.pdf) · [Read online](prescribed-binary-digits/paper/prescribed-binary-digits.md) · [LaTeX sources](prescribed-binary-digits/paper/latex/main.tex) · [Lean proof](prescribed-binary-digits/lean/PrescribedBinaryDigits.lean) · [Verification guide](prescribed-binary-digits/README.md#verify-the-proof) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25642796) · [aiXiv](https://aixiv.online/abs/2612.10762)

## License

© 2026 Peter Hense. The author's original manuscripts, figures, Lean proofs, scripts and documentation are licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/). See the [full license](LICENSE).

When sharing this work, credit Peter Hense, link to the relevant paper and the license, and indicate any changes. Earlier releases distributed under MIT remain available under those terms.

Third-party material retains its own licenses. The [OpenAI Lean sources](01-lindelof-hypothesis/lean/vendor/openai-math/NOTICE.md) retain their [Apache 2.0 license](01-lindelof-hypothesis/lean/vendor/openai-math/LICENSE).
