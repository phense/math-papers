# Published Papers

Preprints, proofs and accompanying materials by Peter Hense.

## Mathematics

### [Number theory](mathematics/number-theory/)

Each entry links to the manuscript, the Lean sources and instructions for checking the proofs. Links to earlier commits use the directory names from those revisions.

#### 01 · [Proof of the Lindelöf hypothesis](mathematics/number-theory/lindelof-hypothesis/)

The paper proves that the Riemann zeta function grows more slowly than every positive power of $t$ on the critical line as $t\to\infty$. The proof uses averaged prime sums and [OpenAI's comparison theorems](mathematics/number-theory/lindelof-hypothesis/lean/vendor/openai-math/NOTICE.md).

[PDF](mathematics/number-theory/lindelof-hypothesis/paper/lindelof-hypothesis.pdf) · [Read online](mathematics/number-theory/lindelof-hypothesis/paper/lindelof-hypothesis.md) · [Lean proof](mathematics/number-theory/lindelof-hypothesis/lean/LindelofHypothesis/LindelofProof.lean) · [Verification guide](mathematics/number-theory/lindelof-hypothesis/README.md#verify-the-proof) · [aiXiv](https://aixiv.online/abs/2612.10752)

#### 02 · [The prime number theorem via averaged prime sums](mathematics/number-theory/von-koch-prime-error/)

For any fixed $a>0$, one inequality for a finite sum over primes up to $n^a$, tested at all sufficiently large integers $n$, characterizes the von Koch bound $\pi(x)-\mathrm{Li}(x)=O(\sqrt{x}\log x)$. Three consecutive square samples of the same sum determine the order of the pointwise prime error. The proof uses the [comparison over the rationals from Paper 01](mathematics/number-theory/lindelof-hypothesis/lean/LindelofHypothesis/ArithmeticAverage.lean).

[PDF](mathematics/number-theory/von-koch-prime-error/paper/von-koch-prime-error.pdf) · [Read online](mathematics/number-theory/von-koch-prime-error/paper/von-koch-prime-error.md) · [Lean proof](mathematics/number-theory/von-koch-prime-error/lean/VonKochPrimeError.lean) · [Verification guide](mathematics/number-theory/von-koch-prime-error/README.md#verify-the-proof) · [aiXiv (Zenodo import)](https://aixiv.online/abs/2612.05067)

#### 02a · [Optimal one-sided smoothing in the prime number theorem](mathematics/number-theory/optimal-one-sided-smoothing/)

How much can a one-sided average reduce the cost of the explicit formula? The paper determines the unique optimal limiting density, gives a rational series for the minimum and shows how a change of shape improves the cost at order $1/\log x$.

[PDF](mathematics/number-theory/optimal-one-sided-smoothing/paper/optimal-one-sided-smoothing.pdf) · [Read online](mathematics/number-theory/optimal-one-sided-smoothing/paper/optimal-one-sided-smoothing.md) · [Lean proof](mathematics/number-theory/optimal-one-sided-smoothing/lean/OneSidedSmoothing.lean) · [Verification guide](mathematics/number-theory/optimal-one-sided-smoothing/README.md#verify-the-proof) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25232919) · [aiXiv](https://aixiv.online/abs/2612.10755)

#### 02b · [Prime powers and the oscillatory structure of the Abel remainder](mathematics/number-theory/signed-abel-remainder/)

The square-root and fourth-root oscillations of the Abel remainder come from the same zeta zeros. Their mixed third moment is positive even if their covariance vanishes. The paper determines the joint logarithmic distribution at every finite set of prime-power scales without assuming linear independence of the zero ordinates.

[PDF](mathematics/number-theory/signed-abel-remainder/paper/signed-abel-remainder.pdf) · [Read online](mathematics/number-theory/signed-abel-remainder/paper/signed-abel-remainder.md) · [Lean proof](mathematics/number-theory/signed-abel-remainder/lean/SignedAbelRemainder.lean) · [Verification guide](mathematics/number-theory/signed-abel-remainder/README.md#verify-the-proof) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25241774) · [aiXiv (Zenodo import)](https://aixiv.online/abs/2612.05852)

#### [Distinct Prime Divisors of Normalized Cyclotomic Values at Two](mathematics/number-theory/cyclotomic-prime-divisors/)

For each of two classes of indices $m<X$, more than $X^{61/100}$ distinct normalized cyclotomic values at two have the required number of distinct prime divisors. The threshold is two divisors for $m\not\equiv4\pmod8$ and three for $m\equiv4\pmod8$. A second count restricts the odd part of the index to at most two prime factors.

[PDF](mathematics/number-theory/cyclotomic-prime-divisors/paper/cyclotomic-prime-divisors.pdf) · [Read online](mathematics/number-theory/cyclotomic-prime-divisors/paper/cyclotomic-prime-divisors.md) · [LaTeX sources](mathematics/number-theory/cyclotomic-prime-divisors/paper/latex/main.tex) · [Lean proof](mathematics/number-theory/cyclotomic-prime-divisors/lean/CyclotomicPrimeDivisors.lean) · [Verification guide](mathematics/number-theory/cyclotomic-prime-divisors/README.md#verify-the-proof) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25642792) · [aiXiv](https://aixiv.online/abs/2612.10758)

#### [Small Prime Factors of Mersenne Numbers and the Order of Two](mathematics/number-theory/mersenne-factors-and-orders/)

The number of primes $p\le x$ for which $2^p-1$ has a prime divisor at most $p^{1+\epsilon}$ is $O(\epsilon\pi(x))$, uniformly for $x\ge2$ and $\epsilon\ge0$. The same sieve bounds the number of odd primes $q\le x$ for which the order of two is a prime power by $O(x/\log^2 x)$. The verification guide explains how to check the unconditional estimates in Lean 4.34.1 alongside the Lean 4.36.0 proofs.

[PDF](mathematics/number-theory/mersenne-factors-and-orders/paper/mersenne-factors-and-orders.pdf) · [Read online](mathematics/number-theory/mersenne-factors-and-orders/paper/mersenne-factors-and-orders.md) · [LaTeX sources](mathematics/number-theory/mersenne-factors-and-orders/paper/latex/main.tex) · [Lean proof](mathematics/number-theory/mersenne-factors-and-orders/lean/MersenneFactorsAndOrders.lean) · [Unconditional estimates](mathematics/number-theory/mersenne-factors-and-orders/lean/splitting/OrderEstimates.lean) · [Verification guide](mathematics/number-theory/mersenne-factors-and-orders/README.md#verify-the-proof) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25642794) · [aiXiv](https://aixiv.online/abs/2612.10761)

#### [Pairwise Coprime Composites with Prescribed Leading and Trailing Binary Digits](mathematics/number-theory/prescribed-binary-digits/)

For every sufficiently large prime $p$, the construction gives a squarefree composite with $p$ binary digits and two long blocks of ones at the ends. Its prime factors are one modulo $2p$ and are disjoint across indices. The blocks have length proportional to $p$ for two or three factors and of order $p/\log p$ for a growing number of factors.

[PDF](mathematics/number-theory/prescribed-binary-digits/paper/prescribed-binary-digits.pdf) · [Read online](mathematics/number-theory/prescribed-binary-digits/paper/prescribed-binary-digits.md) · [LaTeX sources](mathematics/number-theory/prescribed-binary-digits/paper/latex/main.tex) · [Lean proof](mathematics/number-theory/prescribed-binary-digits/lean/PrescribedBinaryDigits.lean) · [Verification guide](mathematics/number-theory/prescribed-binary-digits/README.md#verify-the-proof) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25642796) · [aiXiv](https://aixiv.online/abs/2612.10762)

#### [The Mertens Function, Farey Discrepancies, and Li's Criterion Equivalent to the Riemann Hypothesis in Lean 4](mathematics/number-theory/mertens-farey-li/)

Eleven conditions on Möbius sums, Dirichlet series, Farey discrepancy and Li's coefficients are each equivalent to the Riemann hypothesis. The Lean proof identifies the exact correction between two normalizations of the Farey second moment and shows that a zero off the critical line forces Li's coefficients to be unbounded below.

[PDF](mathematics/number-theory/mertens-farey-li/paper/mertens-farey-li.pdf) · [Read online](mathematics/number-theory/mertens-farey-li/paper/mertens-farey-li.md) · [LaTeX sources](mathematics/number-theory/mertens-farey-li/paper/latex/main.tex) · [Lean proof](mathematics/number-theory/mertens-farey-li/lean/MertensFareyLi.lean) · [Verification guide](mathematics/number-theory/mertens-farey-li/README.md#verify-the-proof) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25693988) · [aiXiv](https://aixiv.online/abs/2612.11472)

#### [The Fourth Moment of Farey Discrepancy](mathematics/number-theory/farey-fourth-moment/)

Under the Riemann hypothesis, the normalized fourth power of the Farey counting error converges weakly to a measure supported on the rationals. A reduced fraction of denominator $q$ receives mass $2I/q^5$, where $I$ is the fourth-power integral of the one-sided profile. Rescaled profiles also approximate the distribution within the shrinking peaks.

[PDF](mathematics/number-theory/farey-fourth-moment/paper/farey-fourth-moment.pdf) · [Read online](mathematics/number-theory/farey-fourth-moment/paper/farey-fourth-moment.md) · [LaTeX sources](mathematics/number-theory/farey-fourth-moment/paper/latex/main.tex) · [Lean proof](mathematics/number-theory/farey-fourth-moment/lean/FareyFourthMoment.lean) · [Verification guide](mathematics/number-theory/farey-fourth-moment/README.md#verify-the-proof) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25694387) · [aiXiv](https://aixiv.online/abs/2612.11474)

#### [Recovering the Nicolas Error from the Abel Remainder](mathematics/number-theory/abel-nicolas-errors/)

Under the Riemann hypothesis, a weighted integral recovers the centered error in Nicolas's primorial product from the Abel remainder. A second integral recovers the remainder from past product values. The paper determines the exact length needed to truncate the exponential kernels at inverse-logarithmic accuracy and the joint logarithmic law at each fixed lag.

[PDF](mathematics/number-theory/abel-nicolas-errors/paper/abel-nicolas-errors.pdf) · [Read online](mathematics/number-theory/abel-nicolas-errors/paper/abel-nicolas-errors.md) · [LaTeX sources](mathematics/number-theory/abel-nicolas-errors/paper/latex/main.tex) · [Lean proof](mathematics/number-theory/abel-nicolas-errors/lean/AbelNicolasErrors.lean) · [Verification guide](mathematics/number-theory/abel-nicolas-errors/README.md#verify-the-proof) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25722315) · [aiXiv](https://aixiv.online/abs/2612.11786)

#### [Polynomial Sampling of Li Coefficients](mathematics/number-theory/polynomial-li-criterion/)

Eventual nonnegativity of the Li coefficients at square indices is equivalent to the Riemann hypothesis. If the hypothesis fails, exponentially negative values occur with bounded gaps in the square roots. The paper extends the test to polynomial samples and characterizes which polynomials work for every reflected multiset under a summability condition.

[PDF](mathematics/number-theory/polynomial-li-criterion/paper/polynomial-li-criterion.pdf) · [Read online](mathematics/number-theory/polynomial-li-criterion/paper/polynomial-li-criterion.md) · [LaTeX sources](mathematics/number-theory/polynomial-li-criterion/paper/latex/main.tex) · [Lean proof](mathematics/number-theory/polynomial-li-criterion/lean/PolynomialLiCriterion.lean) · [Verification guide](mathematics/number-theory/polynomial-li-criterion/README.md#verify-the-proof) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25726878) · [aiXiv](https://aixiv.online/abs/2612.11789)

### [Harmonic analysis](mathematics/harmonic-analysis/)

#### [One-Sided Fourier Optimization at Finite Bandwidth](mathematics/harmonic-analysis/finite-band-fourier-optimization/)

For a prescribed positive mean $a$ and a finite bandwidth $T>0$, every optimizer has order $1+aT$ atoms. All optimizers share the same terminal Fourier modulus. Integrating this quantity over the cutoffs recovers the full minimum, and a shifted geometric grid gives an explicit error bound from finitely many observations.

[PDF](mathematics/harmonic-analysis/finite-band-fourier-optimization/paper/finite-band-fourier-optimization.pdf) · [Read online](mathematics/harmonic-analysis/finite-band-fourier-optimization/paper/finite-band-fourier-optimization.md) · [LaTeX sources](mathematics/harmonic-analysis/finite-band-fourier-optimization/paper/latex/main.tex) · [Lean proof](mathematics/harmonic-analysis/finite-band-fourier-optimization/lean/FiniteBandFourierOptimization.lean) · [Verification guide](mathematics/harmonic-analysis/finite-band-fourier-optimization/README.md#verify-the-proof) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25672399) · [aiXiv](https://aixiv.online/abs/2612.11072)

## Computer science

### [Cryptography](computer-science/cryptography/)

#### [Polynomial Interpolation for Divisor Class Addition on Hyperelliptic Curves](computer-science/cryptography/geometric-jacobians/)

How can a polynomial encode the sum of two divisor classes when the curves meet with multiplicity or the remaining points have no coordinates in the ground field? The paper relates interpolation to Cantor composition and counts the exceptional cases in genus two. The accompanying code compares both methods on nine curves.

[English PDF](computer-science/cryptography/geometric-jacobians/paper/geometric-jacobians.pdf) · [Deutsches PDF](computer-science/cryptography/geometric-jacobians/paper/geometric-jacobians-de.pdf) · [LaTeX](computer-science/cryptography/geometric-jacobians/paper/latex/) · [Python](computer-science/cryptography/geometric-jacobians/python/) · [Lean proofs](computer-science/cryptography/geometric-jacobians/lean/GeometricJacobians.lean) · [Verification guide](computer-science/cryptography/geometric-jacobians/README.md#reproduce-the-checks) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25657360) · [aiXiv](https://aixiv.online/abs/2612.11041)

## Finance

### [Trading](finance/trading/)

#### [Volatility-Capped Trend Following on 2x and 3x Daily-Reset Nasdaq-100 Products under German Retail Taxation](finance/trading/leveraged-trend-vol-cap/)

The study compares two leveraged Nasdaq-100 products and a monthly sector rotation. Section 4.6 examines how a 0.5% moving-average exit buffer changes turnover and drawdown for Amundi 2×.

[PDF](finance/trading/leveraged-trend-vol-cap/paper/leveraged-trend-vol-cap.pdf) · [Read online](finance/trading/leveraged-trend-vol-cap/paper/leveraged-trend-vol-cap.md) · [LaTeX sources](finance/trading/leveraged-trend-vol-cap/paper/latex/main.tex) · [Lean proofs](finance/trading/leveraged-trend-vol-cap/lean/LeveragedTrendVolCap.lean) · [Python](finance/trading/leveraged-trend-vol-cap/python/strategy.py) · [Pine Script](finance/trading/leveraged-trend-vol-cap/tradingview/f6-amundi.pine) · [Indicator guide](finance/trading/leveraged-trend-vol-cap/tradingview/f6-amundi.md)

#### [Mega-Cap Regression-Channel Dislocations and Post-Regression Trailing Stops as a Core-Satellite Overlay](finance/trading/megacap-regression-satellite/)

A large drop below a rising regression line triggers a manual review. A trailing stop activates only when the price recovers to the fitted line. The paired comparison covers eight positions, five still open at the endpoint.

[PDF](finance/trading/megacap-regression-satellite/paper/megacap-regression-satellite.pdf) · [Read online](finance/trading/megacap-regression-satellite/paper/megacap-regression-satellite.md) · [LaTeX sources](finance/trading/megacap-regression-satellite/paper/latex/main.tex) · [Lean proofs](finance/trading/megacap-regression-satellite/lean/MegacapRegressionSatellite.lean) · [Python](finance/trading/megacap-regression-satellite/python/strategy.py)

## License

© 2026 Peter Hense. The author's original manuscripts, figures, Lean proofs, scripts and documentation are licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/). See the [full license](LICENSE).

When sharing this work, credit Peter Hense, link to the relevant paper and the license, and indicate any changes. Earlier releases distributed under MIT remain available under those terms.

Third-party material retains its own licenses. The [OpenAI Lean sources](mathematics/number-theory/lindelof-hypothesis/lean/vendor/openai-math/NOTICE.md) retain their [Apache 2.0 license](mathematics/number-theory/lindelof-hypothesis/lean/vendor/openai-math/LICENSE).
