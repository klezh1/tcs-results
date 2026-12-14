"""Check the 11-city Held–Karp square with exact arithmetic.

Run with Python 3. No external packages are needed.
All edge weights and all dual prices are scaled by four.
"""

from fractions import Fraction
from itertools import combinations, product

CITIES = "droxuabijpq"
RING = set("droxu")
MARKED = set("ro ud ai bp qj".split())
CHEAP = MARKED | set("dr ox xu rp pq qx di dj ij".split())
CROSSINGS = set("ua ub oa ob".split())
TIGHT_EXPENSIVE = CROSSINGS | {"ab"}
PRICES = dict(zip(CITIES, [0, 1, 2, -1, 2, 2, 2, 0, 0, -1, 1]))


def has_edge(edges, e):
    return e in edges or e[::-1] in edges


def rank(rows):
    """Exact Gaussian elimination over the rationals."""
    basis = {}
    for row in rows:
        r = list(map(Fraction, row))
        for col in range(len(r)):
            if not r[col]:
                continue
            if col not in basis:
                basis[col] = [v / r[col] for v in r]
                break
            r = [a - r[col] * b for a, b in zip(r, basis[col])]
    return len(basis)


def check_dual():
    # The single ring multiplier is 1/8, so four times 2 alpha is 1.
    lower = 2 * sum(PRICES.values()) - (len(RING) - 1)
    for u, v in combinations(CITIES, 2):
        e = u + v
        p = PRICES[u] + PRICES[v] - int(u in RING and v in RING)
        if has_edge(MARKED, e):
            assert p > 0
            lower -= p
        elif has_edge(CHEAP, e):
            assert p == 0
        elif has_edge(TIGHT_EXPENSIVE, e):
            assert p == 4
        else:
            assert p < 4
    assert lower == 5

    # At equality the marked edges are unit and the ring cut is tight.
    free = sorted((CHEAP | TIGHT_EXPENSIVE) - MARKED)
    rows = [[v in e for e in free] for v in CITIES]
    rows.append([len(set(e) & RING) == 1 for e in free])
    r = rank(rows)
    assert len(free) - r == 2
    # Each outlet pair has constant total by the equality constraints.
    # Its total is one scaled unit at the checked corners, so
    # nonnegativity bounds each coordinate between zero and one.
    for city in "ab":
        pair = [e in CROSSINGS and city in e for e in free]
        assert rank(rows + [pair]) == r


def check_corner(outlet_a, outlet_b):
    weights = dict.fromkeys(CHEAP | TIGHT_EXPENSIVE, 0)
    weights.update(dict.fromkeys(MARKED, 4))
    s = (outlet_a == "o") + (outlet_b == "o")
    weights.update(dr=2, ox=4-s, xu=2+s, rp=2, pq=2, qx=2, di=1, dj=1, ij=3, ab=3)
    weights[outlet_a + "a"] = weights[outlet_b + "b"] = 1
    assert set(weights) == CHEAP | TIGHT_EXPENSIVE
    assert all(0 <= w <= 4 for w in weights.values())
    assert sum(weights[e] for e in TIGHT_EXPENSIVE) == 5
    assert all(sum(w for e, w in weights.items() if v in e) == 8 for v in CITIES)
    # Use the shore omitting the last city to count each cut once.
    for mask in range(1, 1 << (len(CITIES) - 1)):
        shore = {v for i, v in enumerate(CITIES) if mask >> i & 1}
        assert sum(w for e, w in weights.items() if len(set(e) & shore) == 1) >= 8
    return weights["oa"], weights["ob"]


def main():
    check_dual()
    corners = {check_corner(a, b) for a, b in product("ou", repeat=2)}
    assert corners == set(product((0, 1), repeat=2))
    # The two coordinates determine the point in this two-dimensional
    # face. Each admits precisely its unit interval after scaling.
    tour = "droxuabpqji"
    assert sorted(tour) == sorted(CITIES)
    edges = [u + v for u, v in zip(tour, tour[1:] + tour[:1])]
    assert sum(not has_edge(CHEAP, e) for e in edges) == 2
    print("Verified 4 corners and 4092 cuts. LP value 11 + 5/4. Tour value 11 + 2.")


if __name__ == "__main__":
    main()
