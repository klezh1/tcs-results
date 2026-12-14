#!/usr/bin/env python3
"""Check the rational soft decomposition with the rank-one stopping rule.

Run with Python 3 and the standard library. The input family consists of
50 deterministic weighted graphs, each with 5 to 12 active vertices. The
ambient vertex bound is 256. Implicit isolated vertices contribute only
zero rows to the linear dependencies used for compression.

Each run constructs a decomposition from the all-ones vector. It checks
the degree threshold, the support decrease, the energy and information
charges, the rounding and compression identities, the vertex budgets,
and the final rank condition via inertia on the mean-zero subspace.
All checks use integer or rational arithmetic. The decimal in the final
summary is for display only.
"""

from fractions import Fraction as Q
from random import Random


N = 256
ETA = Q(1, 128)
GRID = N**8
# A rational lower bound on ln(2).
LOG_TWO_LOWER = Q(69, 100)


def psi_piece(x, j):
    return x * (j + Q(1, 2)) - 2**j * x * x + Q(1, 2 ** (j + 1))


def psi(x):
    """The piecewise quadratic function used for the exact potential."""
    if x == 0:
        return Q(0)
    assert 0 < x <= 1
    j = x.denominator.bit_length() - x.numerator.bit_length()
    if x * 2**j > 1:
        j -= 1
    assert Q(1, 2 ** (j + 1)) < x <= Q(1, 2**j)
    return psi_piece(x, j)


def check_knots():
    assert psi(Q(0)) == psi(Q(1)) == 0
    for j in range(1, 1001):
        x = Q(1, 2**j)
        assert psi_piece(x, j) == psi_piece(x, j - 1) == psi(x) == j * x
        derivative_left = j + Q(1, 2) - 2 ** (j + 1) * x
        derivative_right = j - Q(1, 2) - 2**j * x
        assert derivative_left == derivative_right == j - Q(3, 2)
    # ln(2) = 2 sum_{j >= 0} (1/3)^(2j+1) / (2j+1).
    assert 2 * (Q(1, 3) + Q(1, 81)) > LOG_TWO_LOWER


def reweight(w, a):
    return [
        [weight * a[i] * a[j] for j, weight in enumerate(row)]
        for i, row in enumerate(w)
    ]


def marginal(w):
    """Unnormalized first-endpoint weights."""
    return [sum(row) for row in w]


def mass_potential(w):
    weights = marginal(w)
    mass = sum(weights)
    if mass == 0:
        return Q(0), Q(0)
    return mass, mass * sum(psi(weight / mass) for weight in weights)


def energy(w, f):
    return sum(
        weight * (f[i] - f[j]) ** 2
        for i, row in enumerate(w)
        for j, weight in enumerate(row)
    ) / 2


def norm_squared(weights, f):
    return sum(weight * x * x for weight, x in zip(weights, f))


def combine(columns, coefficients):
    return [sum(x * c for x, c in zip(row, coefficients)) for row in zip(*columns)]


def dependence(columns):
    """Find a nonzero rational dependence among more columns than rows."""
    rows = [list(row) for row in zip(*columns)]
    assert len(columns) > len(rows)
    pivots = {}
    for j in range(len(columns)):
        first = len(pivots)
        i = next((t for t in range(first, len(rows)) if rows[t][j]), None)
        if i is None:
            direction = [Q(0)] * len(columns)
            direction[j] = Q(1)
            for column, row in pivots.items():
                direction[column] = -rows[row][j]
            assert not any(combine(columns, direction))
            assert min(direction) < 0 < max(direction)
            return direction
        rows[first], rows[i] = rows[i], rows[first]
        pivot = rows[first][j]
        rows[first] = [x / pivot for x in rows[first]]
        pivots[j] = first
        for t, row in enumerate(rows):
            if t != first:
                rows[t] = [x - row[j] * y for x, y in zip(row, rows[first])]
    raise AssertionError("Expected a dependent column")


def negative_direction(matrix):
    """Exhibit a negative vector, or certify positive semidefiniteness."""
    n = len(matrix)
    for j in range(n):
        if matrix[j][j] < 0:
            return [Q(i == j) for i in range(n)]
        if matrix[j][j] == 0:
            i = next((i for i in range(n) if matrix[i][j]), None)
            if i is not None:
                direction = [Q(0)] * n
                direction[i] = Q(1)
                direction[j] = -(matrix[i][i] + 1) / (2 * matrix[i][j])
                return direction

    k = next((i for i in range(n) if matrix[i][i]), None)
    if k is None:
        return None
    indices = [i for i in range(n) if i != k]
    reduced = [
        [matrix[i][j] - matrix[i][k] * matrix[k][j] / matrix[k][k]
         for j in indices]
        for i in indices
    ]
    direction = negative_direction(reduced)
    if direction is None:
        return None
    entry = -sum(matrix[k][i] * u for i, u in zip(indices, direction)) / matrix[k][k]
    direction.insert(k, entry)
    return direction


def split_witness(w):
    """The normalized median part, or None if the lazy rank is one."""
    weights = marginal(w)
    support = [i for i, weight in enumerate(weights) if weight]
    n = len(weights)
    assert support
    # Eliminate one coordinate using sum_i weights[i] * f[i] = 0.
    last = support[-1]
    form = [
        [((1 - 2 * ETA) * weights[i] if i == j else Q(0)) - w[i][j]
         for j in range(n)]
        for i in range(n)
    ]
    reduced = [
        [form[i][j]
         - (weights[i] * form[last][j] + weights[j] * form[i][last]) / weights[last]
         + weights[i] * weights[j] * form[last][last] / weights[last] ** 2
         for j in support[:-1]]
        for i in support[:-1]
    ]
    direction = negative_direction(reduced)
    if direction is None:
        return None

    f = [Q(0)] * n
    for i, u in zip(support, direction):
        f[i] = u
    f[last] = -sum(x * weight for x, weight in zip(f, weights)) / weights[last]
    assert sum(x * weight for x, weight in zip(f, weights)) == 0
    assert energy(w, f) < 2 * ETA * norm_squared(weights, f)

    cumulative = Q(0)
    for i in sorted(support, key=lambda j: f[j]):
        cumulative += weights[i]
        if 2 * cumulative >= sum(weights):
            median = f[i]
            break
    parts = [
        [max(Q(0), sign * (x - median)) if weight else Q(0)
         for x, weight in zip(f, weights)]
        for sign in (-1, 1)
    ]
    v = max(parts, key=lambda part: norm_squared(weights, part))
    assert 2 * sum(weight for weight, x in zip(weights, v) if x) <= sum(weights)
    assert 2 * norm_squared(weights, v) >= norm_squared(weights, f) > 0
    assert energy(w, v) <= 4 * ETA * norm_squared(weights, v)
    return [x / max(v) for x in v]


def column(w, a):
    return [x * x for x in a] + list(mass_potential(reweight(w, a)))


def moments(w, pieces):
    return combine([column(w, a) for _, a, _ in pieces], [c for c, _, _ in pieces])


def compress(w, pieces, counts):
    original = moments(w, pieces)
    while len(pieces) > len(w) + 2:
        direction = dependence([column(w, a) for _, a, _ in pieces])
        step = min(c / t for t, (c, _, _) in zip(direction, pieces) if t > 0)
        pieces = [
            (c - t * step, a, passed)
            for t, (c, a, passed) in zip(direction, pieces)
            if c != t * step
        ]
        counts["eliminations"] += 1
    assert all(c > 0 and max(a) == 1 and min(a) >= 0 for c, a, _ in pieces)
    assert moments(w, pieces) == original
    assert all(x <= 1 for x in original[:-2])
    return pieces


def decompose(w):
    """Run the algorithm. A piece is (coefficient, vector, passed)."""
    n = len(w)
    assert n <= N and sum(marginal(w)) == 1
    counts = dict(splits=0, trims=0, eliminations=0)
    pieces = [(Q(1), [Q(1)] * n, False)]
    initial_potential = previous = moments(w, pieces)[-1]
    trim_loss = split_loss = rounding_loss = Q(0)

    for _ in range(n):
        if all(passed for _, _, passed in pieces):
            break
        current = []
        for c, a, passed in pieces:
            if passed:
                current.append((c, a, True))
                continue
            while True:
                weights = marginal(reweight(w, a))
                mass = sum(weights)
                if mass == 0:
                    break
                j = next((i for i in range(n) if a[i] and weights[i] * N**4 < mass), None)
                if j is None:
                    break
                a[j] = Q(0)
                decrease = mass - mass_potential(reweight(w, a))[0]
                assert 0 <= decrease <= 2 * mass / N**4
                trim_loss += c * decrease
                counts["trims"] += 1
            if mass == 0:
                continue

            scale = max(a)
            a = [x / scale for x in a]
            c *= scale**2
            piece = reweight(w, a)
            z = split_witness(piece)
            if z is None:
                current.append((c, a, True))
                continue

            first = [2 * x / (1 + x * x) for x in z]
            second = [(1 - x * x) / (1 + x * x) for x in z]
            assert all(u * u + v * v == 1 for u, v in zip(first, second))
            prior_mass, prior_phi = mass_potential(piece)
            child_mass = child_phi = Q(0)
            first_mass = mass_potential(reweight(piece, first))[0]
            for g in (first, second):
                child = [x * y for x, y in zip(a, g)]
                assert sum(x > 0 for x in child) < sum(x > 0 for x in a)
                mass, phi = mass_potential(reweight(w, child))
                child_mass += mass
                child_phi += phi
                if mass == 0:
                    continue
                scale = max(child)
                rounded = [Q((x * GRID) // scale, GRID) for x in child]
                rounded_mass, rounded_phi = mass_potential(reweight(w, rounded))
                decrease = mass - rounded_mass * scale**2
                assert 0 <= decrease <= 2 * scale**2 / GRID
                assert rounded_phi * scale**2 <= phi
                rounding_loss += c * decrease
                if rounded_mass:
                    current.append((c * scale**2, rounded, False))

            alpha = prior_mass - child_mass
            delta = prior_phi - child_phi
            norm = norm_squared(marginal(piece), z)
            assert alpha == energy(piece, first) + energy(piece, second)
            assert alpha <= 16 * ETA * norm
            assert first_mass >= norm / 2
            assert delta >= LOG_TWO_LOWER * first_mass
            assert alpha * LOG_TWO_LOWER <= 32 * ETA * delta
            split_loss += c * alpha
            counts["splits"] += 1

        assert current
        pieces = compress(w, current, counts)
        potential = moments(w, pieces)[-1]
        assert potential <= previous
        previous = potential

    assert all(passed for _, _, passed in pieces)
    for _, a, _ in pieces:
        piece = reweight(w, a)
        assert split_witness(piece) is None
        weights = marginal(piece)
        assert all(weight * N**4 >= sum(weights) for weight in weights if weight)
    total_loss = 1 - moments(w, pieces)[-2]
    assert total_loss == trim_loss + rounding_loss + split_loss
    assert trim_loss <= Q(2, N**2)
    assert rounding_loss <= Q(2 * N**2, GRID)
    assert split_loss * LOG_TWO_LOWER <= 32 * ETA * initial_potential
    return counts, len(pieces), total_loss


def test_graphs():
    rng = Random(53305)
    for case in range(50):
        n = rng.randrange(5, 13)
        w = [[Q(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(i, n):
                numerator = rng.randrange(1, 10)
                denominator = rng.choice([1, 2, 3]) if i == j else 10 ** rng.randrange(3, 9)
                w[i][j] = w[j][i] = Q(numerator, denominator)
        if case % 2 == 0:
            for j in range(n):
                w[-1][j] = w[j][-1] = w[-1][j] / 10**12
        mass = sum(marginal(w))
        yield [[x / mass for x in row] for row in w]


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so all arithmetic checks are enabled")
    check_knots()
    runs = [decompose(w) for w in test_graphs()]
    totals = {key: sum(stats[key] for stats, _, _ in runs) for key in runs[0][0]}
    assert all(totals.values())
    print("Checked the endpoints and 1,000 dyadic knots.")
    print(f"Verified {len(runs)} weighted graphs with {totals['splits']} splits, "
          f"{totals['trims']} trims and {totals['eliminations']} eliminations.")
    print(f"Maximum final family size was {max(size for _, size, _ in runs)}.")
    print(f"Maximum observed loss was {float(max(loss for _, _, loss in runs)):.10f}.")


if __name__ == "__main__":
    main()
