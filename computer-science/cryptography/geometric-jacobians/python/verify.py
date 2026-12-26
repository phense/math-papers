"""Reproduce the finite tables. Run with python3 verify.py, without -O."""
from collections import Counter
from itertools import product
from jacobian import Curve, ONE, ZERO

MODELS = [
    (3, (1, 2, 0, 0, 0, 1)),
    (3, (0, -1, 0, 0, 0, 1)),
    (5, (1, 1, 0, 0, 0, 1)),
    (5, (1, 2, 0, 0, 0, 1)),
    (5, (0, -1, 0, 0, 0, 1)),
    (7, (1, 2, 0, 0, 0, 1)),
    (7, (0, -1, 0, 0, 0, 1)),
    (3, (1, 1, 0, 0, 0, 0, 0, 1)),
    (5, (1, 1, 0, 1)),
]


def quartics(C):
    """Enumerate graphs and their marked residual roots directly."""
    F = range(C.p)
    counts, hist = Counter(), Counter()
    quadratics = [q + ONE for q in product(F, repeat=2)]
    for coeff in product(F, repeat=3):
        L = C.poly(coeff)
        norm = C.norm(L)
        for a in F:
            u = C.poly([-a, 1])
            Q, r = C.divide(norm, u)
            if r:
                continue
            b = C.scale(C.rem(L, u), -1)
            k = sum(not C.rem(Q, A) for A in quadratics)
            counts[u, b] += k
            hist[k] += 1
    return counts, hist


def trial(C):
    J = list(C.elements())
    assert len(set(J)) == len(J)
    table, drops, paths = {}, Counter(), Counter()
    for P, Q in product(J, repeat=2):
        steps = []
        R = C.add(P, Q, steps)
        assert R == C.cantor(P, Q)
        table[P, Q] = R
        d, U, L = steps[0]
        assert not C.rem(C.norm(L), U)
        paths[len(steps) - 1] += 1
        if C.g == 2 and len(U) == 5:
            assert (len(R[0]) == 2) == (len(L) < 4)
            if len(R[0]) == 2:
                drops[R] += 1
    for P in J:
        assert table[P, ZERO] == P
        assert table[P, C.neg(P)] == ZERO
        z = ZERO
        for k in range(14):
            assert C.times(k, P) == z
            assert C.times(-k, P) == C.neg(z)
            z = table[z, P]
        for Q in J:
            assert table[P, Q] == table[Q, P]
            for R in J:
                assert table[table[P, Q], R] == table[P, table[Q, R]]
    print(C.p, C.f, len(J), sorted(paths.items()))
    if C.g == 2:
        theta = [P for P in J if len(P[0]) <= 2]
        n = len(J) - 2 * len(theta) + 2
        expected = Counter({P: n for P in theta if P != ZERO})
        m = len(theta) - 1
        full = len(J) - len(theta)
        predicted = 2*m*n + full*(full-1) - m*(m-1)*(m-2)
        assert paths[1] == predicted
        assert paths[0] + paths[1] == len(J)**2
        counts, hist = quartics(C)
        assert counts == drops == expected
        assert sum(hist.values()) == (len(theta) - 1) * C.p**2
        print(" theta, fibre, histogram", len(theta), n, sorted(hist.items()))


def rejection():
    for args in [(2, (1, 1, 0, 1)), (9, (1, 1, 0, 1)),
                 (5, (1, 1, 1)), (5, (0, 0, 0, 1)),
                 (5, (1, 1, 0, 1, 0)), (5, (1, 1, 0, 1, 5))]:
        try:
            Curve(*args)
        except ValueError:
            continue
        raise AssertionError(args)
    C = Curve(*MODELS[0])
    try:
        C.bezout((), ())
    except ValueError:
        pass
    else:
        raise AssertionError("zero pair accepted")
    for a, b in [(ONE, ()), ((), ONE)]:
        assert C.bezout(a, b)[0] == ONE
    for P in [((), ()), (ONE, ONE), ((0, 1), ()), ((1, 2), ())]:
        try:
            C.check(P)
        except ValueError:
            continue
        raise AssertionError(P)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    rejection()
    for model in MODELS:
        trial(Curve(*model))
