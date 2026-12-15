"""Recheck Section 7 by direct integer sums, independently of Lean's packed products."""

from fractions import Fraction as F
from itertools import accumulate
from pathlib import Path
import re

SOURCE = Path(__file__).resolve().parents[1] / "OneSidedSmoothing"
R = 10**18
TABLE = [0, *accumulate(2 * R // (2 * j - 1) for j in range(1, 12001))]


def read_array(file, name):
    text = (SOURCE / (file + ".lean")).read_text()
    body = text.split("def " + name + " : Vec := ([", 1)[1].split("]", 1)[0]
    values = []
    for count, block in re.findall(r"decode 56 (\d+) (0x[0-9a-fA-F]+)", body):
        x = int(block, 16)
        for _ in range(int(count)):
            x, digit = divmod(x, 2**56)
            values.append(digit - 2**55)
        assert not x
    return values


def correlation(v, k):
    return sum(a * b for a, b in zip(v, v[k:]))


def multiply(u, v):
    result = [0] * (len(u) + len(v) - 1)
    for i, a in enumerate(u):
        for j, b in enumerate(v):
            result[i + j] += a * b
    return result


def lower():
    v = read_array("DualData", "coefficients")
    m, q, M = 6144, 7680, 10**15
    A, B = 5319080144694368468208825580134460, 1953124303356636323906978840576
    S, E = 5272923791004518, 23851797469437676536344
    assert len(v) == 11777 and sum(v) == M and sum(map(abs, v)) <= S
    assert 2 * sum(max(0, -correlation(v, k)) for k in range(1, len(v))) <= E
    for i in range(1536):
        assert max(m + i, len(v) - 1 - m - i) <= q
        value = sum(a * TABLE[abs(j - m - i)] for j, a in enumerate(v))
        assert value <= A + B * (2 * i + 1)
    budget = 256 + F(1, 12 * 256)
    bound = 10 * F("0.6931471803") - (A + S*q + 2*B*budget)/(M*R) - F(8*E, M*M)
    assert bound > F("0.6123905")
    print("Lower bound", bound)


def harmonic_lower(v):
    total = 0
    for k in range(1, len(v)):
        r = correlation(v, k)
        total += r * TABLE[k] - abs(r) * k
    return F(2 * total, R * sum(v)**2)


def upper():
    lengths, u, v = (read_array("PrimalData", name)
                     for name in ("lengths", "rootTrial", "reciprocal"))
    assert len(lengths) == 372 and min(lengths) >= 0
    b = list(accumulate(reversed(lengths)))[::-1]
    assert sum(b) == sum(u) == sum(v) == 10**14
    assert sum((2*i+1)*a for i, a in enumerate(b)) == 256 * sum(b)
    assert len(u) == 2689 and len(v) == 3201
    cu, cw = F("5.6259316260830649"), F("5.6259316710649703")
    assert harmonic_lower(u) >= cu and harmonic_lower(multiply(b, v)) >= cw
    residual = 328976963092501122174
    assert sum(map(abs, multiply(u, v)[1:])) <= residual
    bound = 9 * F("0.6931471808") - (cu+cw)/2 + F(15*residual, 10**28)
    assert bound < F("0.6123935")
    print("Upper bound", bound)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all assertions are checked.")
    log_lower = sum(F(2, 3**j * j) for j in range(1, 22, 2))
    assert F("0.6931471803") < log_lower
    assert log_lower + F(2, 3**23 * 23) * F(9, 8) < F("0.6931471808")
    upper()
    lower()
