# Math Papers

Mathematical preprints and their Lean 4 proofs by Peter Hense.

## 01 · [Proof of the Lindelöf hypothesis](01-lindelof-hypothesis/)

The paper proves that the Riemann zeta function grows more slowly than every positive power of $t$ on the critical line as $t\to\infty$. The proof uses averaged prime sums and [OpenAI's comparison theorems](01-lindelof-hypothesis/lean/vendor/openai-math/NOTICE.md).

[PDF](01-lindelof-hypothesis/paper/lindelof-hypothesis.pdf) · [Read online](01-lindelof-hypothesis/paper/lindelof-hypothesis.md) · [Lean proof](01-lindelof-hypothesis/lean/LindelofHypothesis/LindelofProof.lean) · [Verification guide](01-lindelof-hypothesis/README.md#verify-the-proof)

## 02 · [The prime number theorem via averaged prime sums](02-von-koch-prime-error/)

For any fixed $a>0$, one inequality for a finite sum over primes up to $n^a$, tested at all sufficiently large integers $n$, characterizes the von Koch bound $\pi(x)-\mathrm{Li}(x)=O(\sqrt{x}\log x)$. Three consecutive square samples of the same sum determine the order of the pointwise prime error. The proof uses the [comparison over the rationals from Paper 01](01-lindelof-hypothesis/lean/LindelofHypothesis/ArithmeticAverage.lean).

[PDF](02-von-koch-prime-error/paper/von-koch-prime-error.pdf) · [Read online](02-von-koch-prime-error/paper/von-koch-prime-error.md) · [Lean proof](02-von-koch-prime-error/lean/VonKochPrimeError.lean) · [Verification guide](02-von-koch-prime-error/README.md#verify-the-proof)

## 02a · [Optimal one-sided smoothing in the prime number theorem](02a-optimal-one-sided-smoothing/)

How much can a one-sided average reduce the cost of the explicit formula? The paper determines the unique optimal limiting density, gives a rational series for the minimum and shows how a change of shape improves the cost at order $1/\log x$.

[PDF](02a-optimal-one-sided-smoothing/paper/optimal-one-sided-smoothing.pdf) · [Read online](02a-optimal-one-sided-smoothing/paper/optimal-one-sided-smoothing.md) · [Lean proof](02a-optimal-one-sided-smoothing/lean/OneSidedSmoothing.lean) · [Verification guide](02a-optimal-one-sided-smoothing/README.md#verify-the-proof) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25232919)

## 02b · [Prime powers and the oscillatory structure of the Abel remainder](02b-signed-abel-remainder/)

The square-root and fourth-root oscillations of the Abel remainder come from the same zeta zeros. Their mixed third moment is positive even if their covariance vanishes. The paper determines the joint logarithmic distribution at every finite set of prime-power scales without assuming linear independence of the zero ordinates.

[PDF](02b-signed-abel-remainder/paper/signed-abel-remainder.pdf) · [Read online](02b-signed-abel-remainder/paper/signed-abel-remainder.md) · [Lean proof](02b-signed-abel-remainder/lean/SignedAbelRemainder.lean) · [Verification guide](02b-signed-abel-remainder/README.md#verify-the-proof) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25241774)
