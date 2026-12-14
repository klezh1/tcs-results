"""Exact finite checks for the inverse-trace averaging update in mw.tex.

Use only Python's standard library.  The matrices are small and rational,
and the generated responses are chosen so the tested trace equals zero.
This exercises the update and its rounding, not the full iteration count.
"""

from fractions import Fraction as Q
from random import Random


def scaled(a, c):
    return [[c * x for x in row] for row in a]


def plus(a, b):
    return [[x + y for x, y in zip(s, t)] for s, t in zip(a, b)]


def times(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)]
            for row in a]


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def inverse(a, identity):
    """Gauss-Jordan elimination with positive pivots for a positive matrix."""
    rows = [s + t for s, t in zip(a, identity)]
    d = len(a)
    for i in range(d):
        pivot = rows[i][i]
        assert pivot > 0
        rows[i] = [v / pivot for v in rows[i]]
        for j in range(d):
            if i != j:
                rows[j] = [v - rows[j][i] * w for v, w in zip(rows[j], rows[i])]
    return [row[d:] for row in rows]


def check_dimension(d, rng, rounds=100):
    identity = [[Q(i == j) for j in range(d)] for i in range(d)]
    delta, width = Q(1, 5), 2
    bound = 2 * width + 1
    barrier = 8 * bound * bound / delta
    a = scaled(identity, d * barrier)
    a_inv = inverse(a, identity)
    mesh = Q(1)
    while mesh > delta / (4 * d):
        mesh /= 2
    noncommuting = 0
    for _ in range(rounds):
        sq = times(a_inv, a_inv)
        z = scaled(sq, 1 / trace(sq))
        assert trace(z) == 1
        # Symmetrization gives a contraction by the row-sum bound.
        u = [[Q(rng.randint(-7, 7), 7 * d) for _ in range(d)] for _ in range(d)]
        b = [[(u[i][j] + u[j][i]) / 2 for j in range(d)] for i in range(d)]
        response = plus(b, scaled(identity, -trace(times(b, z))))
        assert trace(times(response, z)) == 0
        assert max(sum(map(abs, row)) for row in response) <= width
        v = [[mesh * round(x / mesh) for x in row] for row in response]
        h = plus(v, scaled(identity, -delta / 2))
        assert trace(times(h, z)) <= -delta / 4
        a = plus(a, scaled(h, -1))
        updated = inverse(a, identity)
        left, right = times(a_inv, h), times(h, a_inv)
        noncommuting += left != right
        linear = times(left, a_inv)
        quadratic = times(times(left, updated), right)
        assert updated == plus(plus(a_inv, linear), quadratic)
        assert trace(linear) <= -(delta / 4) * trace(sq)
        assert trace(quadratic) <= 2 * bound * bound * trace(sq) / barrier
        assert trace(updated) <= trace(a_inv) <= 1 / barrier
        a_inv = updated
    assert noncommuting
    bits = max(max(v.numerator.bit_length(), v.denominator.bit_length())
               for row in a for v in row)
    print(f"Passed {rounds} updates in dimension {d}, {noncommuting} "
          f"noncommuting, at most {bits} bits per final entry.")


if __name__ == "__main__":
    rng = Random(827)
    for dimension in (2, 3, 5):
        check_dimension(dimension, rng)
