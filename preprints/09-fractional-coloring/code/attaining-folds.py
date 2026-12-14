"""Exact finite tests for the eight-color row-price encoding.

The data consist of r disjoint copies of all r-subsets on r+1 points.
The only optimal vector in each component gives value 1/r per point
and the unique optimal row cover gives price 1/r on each row.
Integer prices below are in units of 1/b, where b=r*s. This also
constructs an attaining multicoloring with the forced least fold.
"""

from array import array
from itertools import product
from fractions import Fraction as F


def compatible(a, b):
    return all(x == '?' or y == '?' or x == y for x, y in zip(a, b))


def check(r, omissions):
    assert 2 <= r <= 20
    K = r + 1
    tau = len(omissions) + 1
    width = r.bit_length()
    bits = (r - 1).bit_length() + width
    labels = {
        format(i, '0%db' % (bits - width)) + format(j, '0%db' % width):
        frozenset(i * K + v for v in range(K) if v != j)
        for i in range(r) for j in range(K)
    }
    data = frozenset(range(r * K))
    x = {i: F(1, r) for i in data}
    direction = {i: F(1, r) - int(i == 0) if i < K else F(0) for i in data}
    assert sum(x.values()) == K
    assert sum(direction.values()) == F(1, r)
    for row in labels.values():
        assert sum(x[i] for i in row) == 1
        assert sum(direction[i] for i in row) in {0, 1}
    for i in data:
        assert sum(i in row for row in labels.values()) == r

    markers = []
    for omitted in [None, *omissions]:
        groups = {}
        for word in labels:
            if omitted is not None and (int(word[-width:], 2) ^ (1 << omitted)) < K:
                key = word[:-1-omitted] + '?' + word[len(word)-omitted:]
            else:
                key = word
            groups.setdefault(key, []).append(word)
        for key, group in groups.items():
            rows = [labels[w] for w in group]
            assert frozenset.intersection(*rows)
            assert all(compatible(key, w) == (w in group) for w in labels)
            markers.append((key, frozenset.union(*rows), len(group)))
    M = len(markers)
    B = 100 * bits * K * (M + 1)
    active = 2 * K * M
    alpha = active + 2
    s = K + alpha
    a = F(2 * K * tau + 1, B)
    c = F(s, B)
    assert a < F(1, 10) and c < F(1, 10)
    assert F(active + K, B) < F(1, 10 * bits)
    assert (F(3) - F(1, B)) + 2 + c + 3 * (1-c) + F(2*s+1, B) == 8

    # Enumerate every partial literal assignment. For complete assignments
    # check all subsets of compatible selector blocks at maximal mass.
    tight_rows = 0
    partial_checks = 0
    for pattern in product('01?', repeat=bits):
        code = ''.join(pattern)
        matching = [m for m in markers if compatible(code, m[0])]
        if '?' in code:
            bound = F(bits - code.count('?'), bits) * (1-a)
            bound += F(2*K*len(matching)+K, B)
            assert bound < 1
            partial_checks += 1
            continue
        assert len(matching) == (tau if code in labels else 0)
        for take in product([0, 1], repeat=len(matching)):
            allowed = data
            for bit, mark in zip(take, matching):
                if bit:
                    allowed = allowed & mark[1]
            val = (1-a) + F(2*K*sum(take), B) + sum(x[i] for i in allowed)/B
            if sum(take) == tau:
                assert allowed == labels[code] and val == 1
                tight_rows += 1
            else:
                assert val < 1
            partial_checks += 1
    assert tight_rows == len(labels)

    # Each row clique has price 1/b, the product-law literal prices
    # can be replaced by the following exact integral coupling.
    b = r * s
    price_p_guard = K * r
    price_p_assign = 2*b - price_p_guard
    assert price_p_assign + price_p_guard == 2*b
    for i in range(bits):
        counts = [sum(word[i] == val for word in labels) for val in '01']
        quotas = [b - load for load in counts]
        assert min(quotas) >= 0 and sum(quotas) == price_p_assign
    # First quotas[0] assignments choose literal 0 in each pair.
    # Use one P copy for the first b incident cliques, one for the rest.
    price_u_data = b - r
    price_u_windows = (2*s+1) * r
    assert price_u_data + price_u_windows == 3*b
    assert r * s == b  # private window load
    assert price_u_data + r == b  # dummy and real data loads
    assert s * sum(sum(direction[i] for i in row) for row in labels.values()) / b == F(1, r)

    n_cycle = 3*B - 1
    z = array('I', [0]) * n_cycle
    for idx, (_, _, count) in enumerate(markers):
        assert count <= r
        z[2*K*idx:2*K*(idx+1)] = array('I', [count])*(2*K)
    start0, end0 = active, B - 2
    start1, end1 = end0, end0 + B - 2*K*tau - 1
    assert end0 - start0 == B - alpha and end1 < n_cycle
    z[start0:end0] = array('I', [r])*(end0-start0)
    z[start1:end1] = array('I', [price_p_guard])*(end1-start1)
    assert sum(z) == (K+1)*B*r - b
    prices = array('I', ((K+1)*r - z[i] - z[i-B] - z[i-2*B] for i in range(n_cycle)))
    # An incorrect negative sign or negative price triggers OverflowError.
    current = sum(prices[-B:])
    for j in range(n_cycle):
        current += prices[j] - prices[j-B]
        assert current + z[j] == b
    grand = sum(prices) + len(labels) + 2*b + 3*b + r
    assert grand == 8*b
    # Uniqueness of a row cover follows directly by subtracting equations
    # sharing r-1 columns. Each row then has price 1/(r*s), proving b | b'.
    return n_cycle, partial_checks, r, tau, b


if __name__ == '__main__':
    sizes = [check(2, (0,)), check(3, (0, 1)), check(4, (0, 1)),
             check(5, (0, 1)), check(7, (0, 1, 2)), check(8, (0, 2))]
    print('cycle length, partial and full checks, derivative denominator, selectors per word, least fold')
    for result in sizes:
        print(*result)
    print('Total cycle loads:', sum(v[0] for v in sizes))
    print('Total mixed checks:', sum(v[1] for v in sizes))
