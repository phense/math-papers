#!/usr/bin/env python3
# SPDX-License-Identifier: CC-BY-4.0
"""Exact finite checks of the manuscript's algebra. Run with Python 3.11+.

These use rational arithmetic and do not test any hypothesis on the zeta zeros.
"""

from fractions import Fraction as Q
from math import comb, factorial


def real_terms():
    """Check (12) and (15) including the chosen circle and removable point."""
    checks = boundary = 0
    for radius in (Q(5, 4), Q(3, 2), Q(2)):
        for a in range(-8, 9):
            for b in range(-8, 9):
                x, y = Q(a, 4), Q(b, 4)
                if x*x + y*y > radius**2:
                    continue
                boundary += int(x*x + y*y == radius**2)
                u2 = (1-x)**2 + y*y
                weight = abs(1-x)/(radius-1) + u2/(radius-1)**2
                p, q = Q(1), Q(0)
                for n in range(25):
                    term = 1-p
                    assert abs(term) <= weight * radius**n
                    if n == 2:
                        assert u2 == 2*(1-x)**2 - 2*(1-x) + term
                    p, q = x*p - y*q, x*q + y*p
                    checks += 1
    print(f"{checks} exact real-part bounds, including {boundary} boundary points.")


def modular():
    """The lift proof in the paper covers every modulus, including even ones."""
    def sextic(k):
        return (k*k-13) * (k*k-17) * (k*k-221)

    assert all(any(sextic(k) % m == 0 for k in range(m)) for m in range(2, 501))
    assert {((k*k+1) % 3) for k in range(3)} == {1, 2}
    assert Q(9, 8)**2 * Q(3, 4) < 1

    # In Z[t]/(t^4 - t^2 + 1), let t be a primitive twelfth root.
    # The outer phases have exponents 1, 5 and 9. Their conjugates and the
    # reciprocal phases have negative exponents. The radii factor out.
    def reduce_sum(exponents):
        coeff = [0] * 12
        for j in exponents:
            coeff[j % 12] += 1
        for j in range(11, 3, -1):
            coeff[j-2] += coeff[j]
            coeff[j-4] -= coeff[j]
        return tuple(coeff[:4])

    for n in range(12):
        for sign in (-1, 1):
            zero = reduce_sum(sign*n*j for j in (1, 5, 9)) == (0, 0, 0, 0)
            assert zero == (n % 3 != 0)
    print("Sextic roots for 2 ≤ m ≤ 500 and all 12 residue classes of Figure 1.")


def derivatives():
    """Compare the two derivatives for f(s) = s^d, using a series on the left."""
    for m in range(1, 21):
        for d in range(21):
            # Coefficient in (1-z)^(-d) times m! versus d^m/ds^m of s^(d+m-1).
            left = factorial(m) * comb(d+m-1, m)
            right = 1
            for j in range(m):
                right *= d+m-1-j
            assert left == right
    print("420 monomial checks of the substitution in Section 7.2.")


if __name__ == "__main__":
    real_terms()
    modular()
    derivatives()
