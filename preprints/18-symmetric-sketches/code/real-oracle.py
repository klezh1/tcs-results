"""Test the exact-real scale selection and rounding from glue.tex.

All arithmetic is exact, including the simulated comparisons with the
oracle.  Each original and projected set function is tabulated explicitly
for these small cases.  The two scale ratios are tested on the same inputs.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from random import Random


def hypergraph_costs(size, rng, trial):
    # The random family can contain isolated vertices or be identically zero.
    values = [Q(0), Q(1), Q(1, 13), Q(2**111), Q(1, 2**133), Q(17, 12), Q(100, 3)]
    edges = [rng.randrange(1 << size) for _ in range(trial)]
    weights = {edge: rng.choice(values) for edge in edges}
    return [sum((w for edge, w in weights.items() if edge & s and edge & ~s), Q(0))
            for s in range(1 << size)]


def separates(s, i, j):
    return ((s >> i) & 1) != ((s >> j) & 1)


def scale_list(size, mu, ratio):
    # Repeatedly take the largest remaining element of the closed intervals.
    intervals = [(x, size * size * x) for x in set(mu.values()) if x > 0]
    scales = []
    while intervals:
        t = max(right for _, right in intervals)
        scales.append(t)
        left_endpoint = t / ratio
        intervals = [(left, min(right, left_endpoint))
                     for left, right in intervals if left <= left_endpoint]
    assert all(scales[j] >= ratio * scales[j + 1] for j in range(len(scales) - 1))
    return scales


def classes(size, mu, threshold):
    def same(i, j):
        return i == j or mu[min(i, j), max(i, j)] > threshold

    parts = {sum(1 << j for j in range(size) if same(i, j)) for i in range(size)}
    assert sum(s.bit_count() for s in parts) == size
    return parts


def verify_projection(size, costs, active, t, ratio):
    m = len(active)
    rho, step = Q(1, size**10), Q(1, size**16)
    reps = [(s & -s).bit_length() - 1 for s in active]

    def restrict(s):
        return sum(((s >> i) & 1) << j for j, i in enumerate(reps))

    projected = [None] * (1 << m)
    for s, value in enumerate(costs):
        a = restrict(s)
        if projected[a] is None or value < projected[a]:
            projected[a] = value
    assert max(projected) <= size * size * t
    relevant = 0
    for s, value in enumerate(costs):
        if t / ratio < value <= t:
            kept = projected[restrict(s)]
            assert kept >= value - size * size * rho * t
            assert value / 2 <= kept <= value
            relevant += 1

    full = (1 << m) - 1
    regular = [v / t + (rho if 0 < a < full else Q(0))
               for a, v in enumerate(projected)]
    # Store the rounded values as integers in units of step.
    rounded = [-(-v // step) + a.bit_count() * (m - a.bit_count())
               for a, v in enumerate(regular)]
    assert rounded[0] == rounded[full] == 0
    for a, value in enumerate(regular):
        assert rounded[a] == rounded[full ^ a]
        assert value <= step * rounded[a] <= 2 * value
        assert step * rounded[a] <= size**3
        if 0 < a < full:
            assert value >= rho
    for a, b in product(range(full + 1), repeat=2):
        assert rounded[a] + rounded[b] >= rounded[a | b] + rounded[a & b]
    return relevant


def check(size, costs, ratio):
    mu = {(i, j): min(value for s, value in enumerate(costs) if separates(s, i, j))
          for i, j in combinations(range(size), 2)}
    scales = scale_list(size, mu, ratio)
    for value in set(costs):
        if value:
            assert sum(t / ratio < value <= t for t in scales) == 1

    active_scales = relevant = sum_dimensions = 0
    for t in scales:
        fine = classes(size, mu, t)
        coarse = classes(size, mu, t / size**10)
        assert all(any(a & b == a for b in coarse) for a in fine)
        for u in fine & coarse:
            assert costs[u] <= size * t / size**10
        active = sorted(fine - coarse)
        m = len(active)
        sum_dimensions += m
        assert m <= 2 * (len(fine) - len(coarse))
        if not m:
            assert not any(t / ratio < value <= t for value in costs)
            continue
        assert m >= 2
        active_scales += 1
        relevant += verify_projection(size, costs, active, t, ratio)
    stride, power = 0, 1
    while power < size**10:
        stride += 1
        power *= ratio
    assert sum_dimensions <= 2 * stride * (size - 1)
    assert relevant == sum(value > 0 for value in costs)
    return active_scales, relevant


if __name__ == "__main__":
    rng = Random(7801)
    cases = [(size, hypergraph_costs(size, rng, trial))
             for size in range(2, 8) for trial in range(20)]
    for use_size in (False, True):
        total_active = total_relevant = 0
        for size, costs in cases:
            n_active, n_relevant = check(size, costs, size if use_size else 2)
            total_active += n_active
            total_relevant += n_relevant
        name = "M" if use_size else "2"
        print(f"Ratio {name} passed {len(cases)} instances, "
              f"{total_active} active scales, {total_relevant} positive cut charges.")
