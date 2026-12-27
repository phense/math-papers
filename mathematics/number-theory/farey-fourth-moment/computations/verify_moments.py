#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11,<3.15"
# dependencies = ["python-flint==0.9.0"]
# ///
# SPDX-License-Identifier: CC-BY-4.0
"""Enclose finite Farey integrals and finite profile integrals in Arb balls.

Run with uv run verify_moments.py. No sampling or data files are needed.
Use --quick for the identities at small orders and the first two table rows.
All reported radii apply to finite computations. No tail bound for I is evaluated.
"""

from __future__ import annotations

import argparse
from math import gcd

from flint import arb, ctx, fmpq


def sieve(limit: int) -> tuple[list[int], list[int]]:
    phi = list(range(limit + 1))
    mu = [0] + [1] * limit
    for p in range(2, limit + 1):
        if phi[p] != p:
            continue
        for m in range(p, limit + 1, p):
            phi[m] -= phi[m] // p
            mu[m] *= -1
        for m in range(p * p, limit + 1, p * p):
            mu[m] = 0
    return phi, mu


def gap_check(n: int) -> arb:
    """Independent enumeration and direct integration for the small-order tests."""
    values = sorted(fmpq(a, q) for q in range(1, n + 1) for a in range(1, q + 1) if gcd(a, q) == 1)
    count = len(values)
    left, result = fmpq(0), fmpq(0)
    for i, right in enumerate(values):
        result += ((i - count * left) ** 5 - (i - count * right) ** 5) / (5 * count)
        left = right
    return arb(result / n**3)


def farey(n: int, phi: list[int], mu: list[int]) -> tuple[arb, arb]:
    """Return T_N and the ratio for 1-cos(2πx). Use the exact ranks up to 1/2."""
    count = sum(phi[: n + 1])
    sums = [0] * (n + 1)
    # The final jump has u=0. So does the jump at 1/2 when n>=2.
    s1, s3 = arb(int(n == 1)), arb(int(n == 1))
    s2, s4 = arb(0), arb(0)
    end_terms = 1 + int(n >= 2)
    a, b, c, d, i = 0, 1, 1, n, 1
    while 2 * c < d:
        # The reflected fraction has rank count-i. Its right limit is -u.
        p = i * d - count * c  # u=p/d
        p2, d2 = p * p, d * d
        sums[d] += 10 * p2 * p2 + 20 * p2 * d2 + 2 * d2 * d2
        sine, cosine = (arb(2 * c) / d).sin_cos_pi()
        s1 += 2 * cosine
        s2 += (4 * p) * sine / d
        s3 += (6 * p2 + 2 * d2) * cosine / d2
        s4 += (8 * p * (p2 + d2)) * sine / (d2 * d)
        k = (n + b) // d
        a, b, c, d, i = c, d, k * c - a, k * d - b, i + 1
    if n == 1:
        assert (c, d, i) == (1, 1, 1)
    else:
        assert (c, d, 2 * i) == (1, 2, count)
    assert s1.contains(sum(mu[: n + 1]))
    integral = (arb(end_terms) + sum(arb(v) / q**4 for q, v in enumerate(sums) if v)) / (5 * count)
    # J_k = ∫ exp(2πix) D_N(x)^k dx. Only one component is needed at each step.
    tau = 2 * arb.pi()
    im1 = s1 / tau
    re2 = (2 * count * im1 - s2) / tau
    im3 = (s3 - 3 * count * re2) / tau
    re4 = (4 * count * im3 - s4) / tau
    return integral / n**3, 1 - re4 / integral


def profile_piece(k: int, a: arb, b: int, c: arb) -> arb:
    """Integrate (a-b/t-c*t)^4 on [k,k+1] by its Laurent coefficients."""
    if k == 0:
        return c**4 / 5
    square = [arb(b**2), -2 * b * a, a * a + 2 * b * c, -2 * a * c, c * c]
    fourth = [arb(0) for _ in range(9)]
    for i, x in enumerate(square):
        for j, y in enumerate(square):
            fourth[i + j] += x * y
    area = arb(0)
    for power, coefficient in enumerate(fourth, start=-4):
        e = power + 1
        if e == 0:
            factor = (arb(1) / k).log1p()
        else:
            factor = (arb(k + 1) ** e - arb(k) ** e) / e
        area += coefficient * factor
    assert area > 0
    return area


def show(x: arb) -> str:
    assert x.is_finite() and x.rel_accuracy_bits() > 100, x
    return x.str(23, radius=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true")
    args = parser.parse_args()
    ctx.prec = 256
    phi, mu = sieve(10000)
    for n in range(1, 33):
        value, ratio = farey(n, phi, mu)
        assert value.overlaps(gap_check(n))
        assert 0 < ratio < 2
    tau = 2 * arb.pi()
    assert farey(1, phi, mu)[1].overlaps(1 - 5 * (4 / tau**2 - 24 / tau**4))
    print("Arb precision 256 bits. T_N and the normalized integral of 1-cos(2πx).")
    print("Limit ratio", show(1 - 90 / arb.pi() ** 4), flush=True)
    for k in range(8, 10 if args.quick else 14):
        n = 2**k
        value, ratio = farey(n, phi, mu)
        print(f"N={n} A={sum(phi[:n+1])}", show(value), show(ratio), flush=True)
    print("Finite profile integral, both cutoffs, then all denominators with the same finite t cutoff.")
    c, a, b, area, weight = 3 / arb.pi() ** 2, arb(0), 0, arb(0), arb(0)
    for k in range(100 if args.quick else 10000):
        if k:
            a += arb(phi[k]) / k
            b += phi[k]
            weight += arb(phi[k]) / k**5
        area += profile_piece(k, a, b, c)
        if k + 1 in (100, 1000, 10000):
            print(f"T={k+1} Q={k}", show(area), show(2 * weight * area),
                  show(2 * arb(4).zeta() / arb(5).zeta() * area), flush=True)


if __name__ == "__main__":
    main()
