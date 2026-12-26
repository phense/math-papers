"""Odd monic hyperelliptic curves over small prime fields.
Coefficients ascend. The empty tuple is zero. Educational, variable time.
SPDX-License-Identifier: CC-BY-4.0
"""
from itertools import product
from math import isqrt

ONE = (1,)
ZERO = (ONE, ())


class Curve:
    def __init__(self, p, f):
        if type(p) is not int or p < 3 or any(
                p % i == 0 for i in range(2, isqrt(p) + 1)):
            raise ValueError("use an odd prime")
        self.p = p
        f = tuple(f)
        self.f = self.poly(f)
        if len(self.f) != len(f):
            raise ValueError("leading coefficient vanishes modulo p")
        self.g = (len(self.f) - 2) // 2
        if self.g < 1 or len(self.f) % 2 or self.f[-1] != 1:
            raise ValueError("expected monic odd degree >= 3")
        df = self.poly(i * c for i, c in enumerate(self.f) if i)
        if self.gcd(self.f, df) != ONE:
            raise ValueError("singular model")

    def poly(self, values):
        a = []
        for v in values:
            if type(v) is not int:
                raise ValueError("integer coefficient required")
            a.append(v % self.p)
        while a and not a[-1]:
            a.pop()
        return tuple(a)

    def addp(self, a, b):
        size = max(len(a), len(b))
        return self.poly(x + y for x, y in zip(
            a + (0,) * (size - len(a)), b + (0,) * (size - len(b))))

    def scale(self, a, c):
        return self.poly(x * c for x in a)

    def sub(self, a, b):
        return self.addp(a, self.scale(b, -1))

    def mul(self, a, b):
        out = [0] * (len(a) + len(b))
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] += x * y
        return self.poly(out)

    def monic(self, a):
        if not a:
            raise ZeroDivisionError("zero has no monic associate")
        return self.scale(a, pow(a[-1], -1, self.p))

    def divide(self, a, b):
        if not b:
            raise ZeroDivisionError
        inv = pow(b[-1], -1, self.p)
        q = [0] * max(0, len(a) - len(b) + 1)
        while len(a) >= len(b):
            i = len(a) - len(b)
            q[i] = a[-1] * inv % self.p
            a = self.sub(a, (0,) * i + self.scale(b, q[i]))
        return self.poly(q), a

    def exact(self, a, b):
        q, r = self.divide(a, b)
        if r:
            raise ArithmeticError("inexact division")
        return q

    def rem(self, a, b):
        return self.divide(a, b)[1]

    def gcd(self, a, b):
        while b:
            a, b = b, self.rem(a, b)
        return self.monic(a) if a else ()

    def bezout(self, a, b):
        if not a and not b:
            raise ValueError("zero pair has no monic gcd")
        s, t, u, v = ONE, (), (), ONE
        while b:
            q, r = self.divide(a, b)
            a, b = b, r
            s, u = u, self.sub(s, self.mul(q, u))
            t, v = v, self.sub(t, self.mul(q, v))
        inv = pow(a[-1], -1, self.p)
        return tuple(self.scale(x, inv) for x in (a, s, t))

    def norm(self, v):
        return self.sub(self.f, self.mul(v, v))

    def check(self, pair):
        u, v = pair
        if (not u or u[-1] != 1 or len(u) > self.g + 1
                or len(v) >= len(u) or u != self.poly(u)
                or v != self.poly(v) or self.rem(self.norm(v), u)):
            raise ValueError("invalid reduced pair")
        return pair

    def neg(self, pair):
        u, v = self.check(pair)
        return u, self.scale(v, -1)

    def solve(self, rows, n):
        """Gauss-Jordan with a unique-solution contract."""
        for j in range(n):
            pivot = next((i for i in range(j, len(rows))
                          if rows[i][j]), None)
            if pivot is None:
                raise ArithmeticError("rank loss")
            rows[j], rows[pivot] = rows[pivot], rows[j]
            inv = pow(rows[j][j], -1, self.p)
            rows[j] = [x * inv % self.p for x in rows[j]]
            for i, row in enumerate(rows):
                if i != j and row[j]:
                    rows[i] = [(x - row[j] * y) % self.p
                               for x, y in zip(row, rows[j])]
        if any(row[-1] for row in rows[n:]):
            raise ArithmeticError("inconsistent contact")
        return self.poly(row[-1] for row in rows[:n])

    def contact(self, a, b, c, h, v, w):
        U = self.mul(a, b)
        n = len(U) - 1
        rows = []
        for coeff, rhs, modulus in ((ONE, v, a), (ONE, w, b),
                                    (c, h, U)):
            def column(poly):
                r = self.rem(poly, modulus)
                return r + (0,) * (len(modulus) - 1 - len(r))

            cols = [column((0,) * j + coeff) for j in range(n)]
            rows.extend(map(list, zip(*cols, column(rhs))))
        return U, self.solve(rows, n)

    def compose(self, P, Q):
        u, v = self.check(P)
        z, w = self.check(Q)
        total = self.addp(v, w)
        d = self.gcd(self.gcd(u, z), total)
        a, b, c, h = (self.exact(x, d) for x in
                      (u, z, total, self.addp(self.f, self.mul(v, w))))
        U, L = self.contact(a, b, c, h, v, w)
        return d, U, L

    def reduce(self, U, L, trace=None):
        while len(U) > self.g + 1:
            q = self.exact(self.norm(L), U)
            U = self.monic(q)
            L = self.rem(self.scale(L, -1), U)
            if trace is not None:
                trace.append((q, U, L))
        return self.check((U, L))

    def add(self, P, Q, trace=None):
        d, U, L = self.compose(P, Q)
        if trace is not None:
            trace.append((d, U, L))
        return self.reduce(U, L, trace)

    def cantor(self, P, Q):
        """Independent composition, shared reduction."""
        u, v = self.check(P)
        z, w = self.check(Q)
        g, i, j = self.bezout(u, z)
        d, t, r = self.bezout(g, self.addp(v, w))
        U = self.exact(self.mul(u, z), self.mul(d, d))
        first = self.mul(self.mul(i, u), w)
        second = self.mul(self.mul(j, z), v)
        third = self.mul(r, self.addp(self.f, self.mul(v, w)))
        num = self.addp(self.mul(t, self.addp(first, second)), third)
        return self.reduce(U, self.rem(self.exact(num, d), U))

    def times(self, k, P):
        if type(k) is not int:
            raise ValueError("integer multiplier required")
        self.check(P)
        if k < 0:
            P = self.neg(P)
        Z = ZERO
        for bit in bin(abs(k))[2:]:
            Z = self.add(Z, Z)
            if bit == "1":
                Z = self.add(Z, P)
        return Z

    def elements(self):
        """Exhaustive enumeration for tiny examples only."""
        for degree in range(self.g + 1):
            words = list(product(range(self.p), repeat=degree))
            for prefix in words:
                u = prefix + ONE
                for word in words:
                    v = self.poly(word)
                    if not self.rem(self.norm(v), u):
                        yield u, v
