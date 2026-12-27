#!/usr/bin/env python3
# SPDX-License-Identifier: CC-BY-4.0
"""Exact finite checks of the conventions and the rational enclosure in Paper 05.

Run with Python 3.10 or later. These finite checks supplement the Lean proofs.
"""
from fractions import Fraction as F
from math import gcd, isqrt


def check(ok, context):
    if not ok:
        raise ArithmeticError(str(context))


def mu(n):
    value, d = 1, 2
    while d * d <= n:
        if n % d == 0:
            n //= d
            if n % d == 0:
                return 0
            value *= -1
        d += 1
    return -value if n > 1 else value


def arithmetic(bound):
    m = [0]
    reciprocal = [F(0)]
    squarefree = 0
    for n in range(1, bound + 1):
        m.append(m[-1] + mu(n))
        reciprocal.append(reciprocal[-1] + F(mu(n), n))
        squarefree += int(all(n % (d*d) for d in range(2, isqrt(n) + 1)))
        check(n * reciprocal[n] - sum(reciprocal[:n]) == m[n], ("Abel", n))
        check(sum(mu(d) for d in range(1, isqrt(n) + 1) if n % (d*d) == 0) == mu(n)**2,
              ("square divisors", n))
        for r in (0, 1, 2, 3):
            x = n + F(r, 4)
            y = 1  # Compute floor(x^(2/5)) by exact fifth-power comparisons.
            while (y + 1)**5 <= x**2:
                y += 1
            k = x // (y + 1)**2
            small = sum(mu(d) * (x // (d*d)) for d in range(1, y+1))
            large = sum(m[isqrt(x // j)] - m[y] for j in range(1, k+1))
            check(small + large == squarefree, ("hyperbola", x, y, k))
    return m


def abs_primitive(v):
    return v * abs(v) / 2


def farey(n, m):
    fractions = sorted(F(a, q) for q in range(1, n+1)
                       for a in range(1, q+1) if gcd(a, q) == 1)
    a = len(fractions)
    check(fractions[0] == F(1, n) and fractions[-1] == 1 and 4*a >= n*n, ("endpoints", n))
    check(2*a-1 == sum(gcd(j,k) == 1 for j in range(1,n+1) for k in range(1,n+1)),
          ("cardinality", n))
    shifts = [r - F(i, a) for i, r in enumerate(fractions, 1)]
    s1 = sum(map(abs, shifts))
    s2 = sum(v*v for v in shifts)
    mean = first = second = centered = F(0)
    left = F(0)
    # Integrate each affine segment directly, independently of the jump formula.
    for i, right in enumerate(fractions):
        u, v = i - a*left, i - a*right
        mean += (u*u - v*v) / (2*a)
        first += (abs_primitive(u) - abs_primitive(v)) / a
        second += (u**3 - v**3) / (3*a)
        centered += ((u + F(1, 2))**3 - (v + F(1, 2))**3) / (3*a)
        check(v+1 == -a*shifts[i], ("jump", n, right))
        left = right
    check(mean == -F(1, 2) and sum(shifts) == 0, ("mean", n))
    # Average the intervals for a shift and its reflection before integrating |v|.
    excess = sum(max(1 - abs(a*v), 0)**2 for v in shifts) / (2*a)
    check(first - s1 == excess and F(1, 2*a) <= excess <= F(1, 2), ("first moment", n))
    check((excess == F(1, 2)) == (n <= 2), ("first-moment equality", n))
    check(second == a*s2 + F(1, 3), ("second moment", n))
    check(centered == a*s2 + F(1, 12), ("centered second moment", n))
    double = sum(F(m[n//j]*m[n//k]*gcd(j, k)**2, j*k)
                 for j in range(1, n+1) for k in range(1, n+1))
    check(double == 12*centered, ("Franel", n))
    if n == 1:
        check(s1 == 0 and m[n] == 1, "The discrete inequality fails at order one")
    else:
        check(abs(m[n]) <= 2 * F("3.14159") * s1, ("discrete inequality", n))
    if n == 2:
        check(s1 == 0 and m[n] == 0, "The discrete inequality is an equality at order two")
    check(abs(m[n]) <= 2 * F("3.14159") * first, ("continuous inequality", n))
    # Every discontinuity of a sawtooth k*x, k <= n, is in this list.
    check(sum(m[n//k] for k in range(1, n+1)) == 1, ("Möbius constant", n))
    for i, r in enumerate([F(0), *fractions]):
        rhs = -sum(m[n//k] * ((k * r) % 1) for k in range(1, n+1))
        check(i - a*r == rhs, ("right-continuous value", n, r))
    if n in (1, 5):
        print(f"N={n}, A={a}, S1={s1}, S2={s2}, I1={first}, I2={second}, centered={centered}")


def atan_bounds(b):
    # Terms j=0,...,5 give a lower sum at 1/b. The next term bounds the error.
    lower = sum(F((-1)**j, (2*j+1)*b**(2*j+1)) for j in range(6))
    return lower, lower + F(1, 13*b**13)


def log_bounds(x):
    z = (x - 1) / (x + 1)
    check(0 <= z < 1, ("logarithm", x))
    s = 2 * sum(z**(2*j+1) / (2*j+1) for j in range(9))
    return s, s + 2*z**19 / (19*(1-z*z))


def pairing():
    """Test (25), (31) and (32) exactly at nonzero rational complex arguments."""
    def add(a, b):
        return a[0]+b[0], a[1]+b[1]

    def mul(a, b):
        return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]

    def inv(a):
        s = a[0]**2+a[1]**2
        return a[0]/s, -a[1]/s

    def scale(a, k):
        return a[0]*k, a[1]*k

    def sub(a, b):
        return add(a, scale(b, -1))

    one, zero = (F(1), F(0)), (F(0), F(0))
    cases = 0
    for sigma in (F(1, 7), F(1, 2), F(6, 7)):
        for t in (F(0), F(1, 4), F(-1, 4), F(3), F(73, 5)):
            rho = sigma, t
            wp = sub(one, inv(sub(one, rho)))
            w = sub(one, inv(rho))
            check(wp == inv(w), ("zero reflection", rho))
            positive = negative = one
            inner = one
            total = geometric = remainder = zero
            for n in range(21):
                # Before the update inner sums powers with exponents -n through n.
                total = add(total, inner)
                geometric = add(geometric, positive)
                positive = mul(positive, w)
                negative = mul(negative, wp)
                lhs = sub(one, positive)
                gap = sub(one, w)
                check(lhs == sub(scale(gap, n+1), mul(mul(gap, gap), remainder)),
                      ("geometric difference", rho, n))
                pair = add(lhs, sub(one, negative))
                check(mul(mul(rho, sub(one, rho)), pair) == total,
                      ("paired Laurent polynomial", rho, n))
                remainder = add(remainder, geometric)
                inner = add(inner, add(positive, negative))
                cases += 1
    print(f"Checked {cases} pairs of an argument and an exponent in the zero identities.")


def coefficient():
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    lo, hi = F("3.14159"), F("3.14160")
    check(lo < 16*a - 4*d < 16*b - 4*c < hi, "Machin bounds")
    l2, u2 = log_bounds(F(2))
    h = sum(F(1, j) for j in range(1, 33))
    g0 = h - 5*u2 - F(1, 64)
    g1 = h - 5*l2 - F(1, 64) + F(1, 6*32**3) + F(1, 12*32**2)
    l0 = 3*l2 + log_bounds(lo/2)[0]
    l1 = 3*u2 + log_bounds(hi/2)[1]
    check(F("0.5771") < g0 < g1 < F("0.5773"), "Euler constant bounds")
    check(F("2.5310") < l0 < l1 < F("2.5311"), "log(4*pi) bounds")
    check(F(45, 2000) < F("0.0230") < 1 + (g0-l1)/2 < 1 + (g1-l0)/2
          < F("0.02315") < F(47, 2000), "Li bounds")
    print("Rational enclosures for pi, gamma, log(4*pi) and lambda_1 passed.")


if __name__ == "__main__":
    coefficient()
    pairing()
    mertens = arithmetic(512)
    for order in range(1, 41):
        farey(order, mertens)
    print("Checked Abel at 512 integers, Q at 2,048 quarter steps and all Farey orders 1 to 40.")
