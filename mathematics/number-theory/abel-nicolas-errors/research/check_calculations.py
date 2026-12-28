#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = ["mpmath==1.3.0"]
# ///
# SPDX-License-Identifier: CC-BY-4.0
"""Independent checks for the paper. Run with uv run check_calculations.py.

The first check uses exact rational intervals. The others are numerical
regression checks on a finite interval and on a resonant trigonometric
polynomial. None of the numerical tolerances is used in the proofs.
"""
from fractions import Fraction as Q

from mpmath import mp


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def arctan_sum(n, length):
    """Truncate the alternating series for arctan(1/n)."""
    return sum(Q((-1)**j, n**(2*j+1)*(2*j+1)) for j in range(length))


def log_bounds(x):
    require(x > 1, "log series domain")
    z = (x - 1) / (x + 1)
    lo = 2 * sum(z**(2*j+1) / (2*j+1) for j in range(10))
    return lo, lo + 2*z**21 / (21*(1-z*z))


def decimal_check():
    lo = 16*arctan_sum(5, 8) - 4*arctan_sum(239, 5)
    hi = 16*arctan_sum(5, 9) - 4*arctan_sum(239, 4)
    require(Q("3.14159") < lo < hi < Q("3.14160"), "Machin's formula")
    harmonic = sum(Q(1, j) for j in range(1, 101))
    require(Q("5.18737") < harmonic < Q("5.18738"), "harmonic sum")
    log2_lo, log2_hi = log_bounds(Q(2))
    a, b = log_bounds(Q(5, 4))
    require(Q("4.60517") < 6*log2_lo + 2*a < 6*log2_hi + 2*b < Q("4.60518"),
            "log 100")
    require(Q("2.531") < 3*log2_lo + log_bounds(Q("3.14159")/2)[0] <
            3*log2_hi + log_bounds(Q("3.14160")/2)[1] < Q("2.532"), "log(4 pi)")
    require(2 + Q("5.18737") - Q("4.60518") - Q(1, 200) - Q("2.532") > 0,
            "positive mass")
    require(2 + Q("5.18738") - Q("4.60517") - Q(1, 202) - Q("2.531") < Q("0.047"),
            "upper mass")
    require(1 - Q("0.047")/4 == Q(3953, 4000) > Q(31, 32), "correlation")
    print("All rational intervals passed.")


PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
END = PRIMES[-1]


def theta(x):
    return mp.fsum(mp.log(p) for p in PRIMES if p <= x)


def Q_product(x):
    reciprocal = -mp.fsum(mp.log1p(-mp.mpf(1)/p) for p in PRIMES if p <= x)
    return reciprocal - mp.euler - mp.log(mp.log(theta(x)))


def D(x):
    li = mp.ei(mp.log(x)) - mp.ei(mp.log(2))
    return sum(p <= x for p in PRIMES) - li - (theta(x) - x)/mp.log(x)


def Z(x):
    """X(log x) minus its centering constant."""
    return mp.log(x)**2 * D(x) / mp.sqrt(x)


def Y(x):
    """The centered product observation at log x."""
    return mp.log(x)*mp.sqrt(x)*Q_product(x) - 2


def integrate(f, x, y):
    require(2 <= x <= y <= END, "finite interval")
    if x == y:
        return mp.mpf(0)
    return mp.quad(f, [x, *(p for p in PRIMES if x < p < y), y])


def tail_density(t):
    return (theta(t)-t)*(1+mp.log(t))/(t*mp.log(t))**2


def H(x):
    """Replace the infinite tail by the integral to END in all identities."""
    return integrate(tail_density, x, END)


def J(x):
    return H(x) + (1+mp.log(x))*D(x)/x


def phi(x):
    return x/(1+mp.log(x))


def arithmetic_residuals():
    s = mp.mpf(3)
    for x in [3, mp.mpf("4.999"), 5, mp.mpf("5.001"), 11, mp.mpf("15.5"), 31]:
        u = mp.log(x)
        yield D(x) - 2/mp.log(2) - integrate(
            lambda t: (theta(t)-t)/(t*mp.log(t)**2), 2, x)
        yield J(x) - J(END) - integrate(lambda t: mp.log(t)/t**2 * D(t), x, END)

        # The finite form of (26) has the extra upper endpoint u sqrt(x) J(END).
        future = integrate(lambda t: mp.sqrt(x/t)*u/mp.log(t)*Z(t)/t, x, END)
        predicted_y = -2 + (1+1/u)*Z(x) - future - u*mp.sqrt(x)*J(END)
        yield Y(x) - predicted_y - u*mp.sqrt(x)*(Q_product(x)+H(x))

        # Integrate the H term in (28) in the other order to avoid nested quadrature.
        defect_integral = integrate(
            lambda t: mp.log(t)*Q_product(t)/(1+mp.log(t))**2
            + (phi(t)-phi(s))*tail_density(t), s, x) + (phi(x)-phi(s))*H(x)
        defect = x*u*(Q_product(x)+H(x))/(1+u)**2
        past = integrate(lambda t: (Y(t)+2)/mp.sqrt(t)/(1+mp.log(t))**2, s, x)
        predicted_x = 2 + u/(u+1)*(Y(x)+2) - u**2/mp.sqrt(x)*past
        yield (Z(x)+2 - predicted_x) - u**2/mp.sqrt(x)*(
            phi(s)*J(s) + defect_integral - (u+1)/u*defect)


def spectral_residuals():
    # Deliberately dependent positive frequencies with unequal multiplicities.
    modes = [(5, 2), (10, 1), (15, 3)]
    half = mp.mpf("0.5")

    def A(t):
        return 2*mp.re(mp.fsum(-m/(half+mp.j*g)**2 * mp.exp(mp.j*g*t) for g, m in modes))

    def B(t):
        return 2*mp.fsum(m/(g*g+half**2) * mp.cos(g*t) for g, m in modes)

    def mean(f):
        # The product frequencies are integers of absolute value at most 30.
        return mp.fsum(f(mp.pi*2*i/64) for i in range(64))/64

    V = 2*mp.fsum(m*m/(g*g+half**2)**2 for g, m in modes)
    W = 2*mp.fsum(m*m/(g*g+half**2)**3 for g, m in modes)
    yield mean(lambda t: A(t)**2) - V
    yield mean(lambda t: B(t)**2) - V
    yield mean(lambda t: (A(t)-B(t))**2) - W
    yield mean(lambda t: A(t)*B(t)) - V + W/2
    yield mean(lambda t: A(t)*mp.diff(B, t)) - V + W/4
    for direction, f, g in [(1, A, B), (-1, B, A)]:
        for u, length in [(8, 0), (20, 2*mp.log(20)), (33, mp.log(33))]:
            end = u + direction*length
            integral = mp.quad(lambda t: mp.exp(-t/2)*f(u+direction*t), [0, length])
            yield f(u) - integral - g(u) - mp.exp(-length/2)*(f(end)-g(end))


def main():
    decimal_check()
    with mp.workdps(55):
        for test, count in [(arithmetic_residuals, 28), (spectral_residuals, 11)]:
            errors = list(map(abs, test()))
            require(len(errors) == count, "test count")
            require(all(e < mp.mpf("1e-44") for e in errors), test.__name__)
            print(f"{test.__name__} passed {count} checks. Maximum {mp.nstr(max(errors), 6)}.")


if __name__ == "__main__":
    main()
