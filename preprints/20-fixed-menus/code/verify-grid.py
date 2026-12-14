"""Exact independent checks for fixed-menu-assignment.tex. Run with Python 3.10 or newer.

No optimization packages or external data are required. The order and count
tables are compared to the manuscript in ../build.
"""

from collections import Counter
from itertools import combinations, permutations, product
from math import factorial
from pathlib import Path


VERTICES = "PQLRabcd"
ROWS, COLUMNS, CELLS = "PQ", "LR", "abcd"
EDGES = "PQ PL PR QL QR Pa Pb Qc Qd La Lc Rb Rd ab cd".split()
NEIGHBORS = {
    v: set("".join(edge for edge in EDGES if v in edge)) - {v} for v in VERTICES
}

# Suffixes, total weight, target saving, suffix weights, and printed order counts.
SUFFIXES = ("Pcd", "PLbd", "acLR", "PLR", "LRac")
CLASSES = {
    "General": (13, 4, (4, 6, 3, 0, 0), ("8", "7", "13/2", "13/2", "31/4", "8", "6", "13/2")),
    "Coverage": (16, 5, (4, 8, 0, 2, 2), ("9", "8", "9", "8", "10", "9", "8", "8")),
}
MAX_ORDERS = {
    "P": ("QRacP|Lbd", "QLbdP|Rac", "LRbcdP|Qa"),
    "L": ("PLRacd|Qb", "QLbPd|Rac", "QRac|PLbd"),
    "a": ("LQRab|Pcd", "PRac|QLbd", "PbdQ|LRac"),
}
SCALE = 4 * factorial(5)  # Four permutations, then every ordering of the prefix.


def check(condition, *detail):
    if not condition:
        raise ArithmeticError(detail)


def compare_source():
    source = Path(__file__).resolve().parents[1] / "build" / "fixed-menu-assignment.tex"
    if not source.is_file():
        print("No adjacent manuscript. Using embedded tables.")
        return
    text = "".join(source.read_text(encoding="utf-8").split())
    check("&".join(SUFFIXES) in text, "Suffix labels")
    for name, (k, m, multiplicities, printed) in CLASSES.items():
        check(name + "}&" + "&".join(map(str, (k, m) + multiplicities)) in text,
              "Suffix weights", name)
        check(name + "}&" + "&".join(printed) in text, "Order counts", name)
    for minimum, orders in MAX_ORDERS.items():
        tex = minimum + "&" + "&".join(order.replace("|", r"\mid") for order in orders)
        check(tex in text, "Maximum-fee orders", minimum)
    print("Printed order lists, weights and counts agree with fixed-menu-assignment.tex.")


def transform(s, row_swap, col_swap):
    rows = ROWS[::-1] if row_swap else ROWS
    cols = COLUMNS[::-1] if col_swap else COLUMNS
    cells = "".join(CELLS[i ^ (2 * row_swap) ^ col_swap] for i in range(4))
    labels = rows + cols + cells
    return "".join(labels[VERTICES.index(v)] for v in s)


def images(s):
    return [transform(s, i, j) for i, j in product((0, 1), repeat=2)]


def canonical(s):
    return min("".join(sorted(t)) for t in images(s))


def unit(s):
    """Formal variable for the averaged rank rho(s), with rho(empty) = 0."""
    return Counter({canonical(s): 1}) if s else Counter()


def linear(*terms):
    result = Counter()
    for coefficient, vector in terms:
        for variable, value in vector.items():
            result[variable] += coefficient * value
    return Counter({v: z for v, z in result.items() if z})


def conditional(v, later):
    return linear((1, unit(v + later)), (-1, unit(later)))


def later_neighbors(v, vertices):
    return "".join(w for w in vertices if w in NEIGHBORS[v])


def suffix_formula(s):
    return linear(*[(1, conditional(v, later_neighbors(v, s[i + 1:])))
                    for i, v in enumerate(s)])


def polynomial_identity():
    """Check the symbolic expressions and a decomposition into valid slacks."""
    h, m, u, v = map(unit, ("P", "L", "a", "ab"))
    t, e = conditional("a", "L"), conditional("P", "Lb")
    terms = (
        linear((1, h), (1, v)),
        linear((1, m), (2, u), (1, e)),
        linear((2, m), (2, t)),
        linear((2, m), (1, conditional("P", "LR"))),
        linear((1, m), (2, u), (1, conditional("L", "ac"))),
    )
    for name, expected in zip(SUFFIXES, terms):
        check(suffix_formula(name) == expected, "Suffix identity", name)
    w = linear((2, h), (2, m), (4, u))
    general = linear(*zip(CLASSES["General"][2], terms), (-4, w))
    # All the following are nonnegative by monotonicity and submodularity.
    mono_1 = linear((1, unit("PLb")), (-1, h))
    mono_2 = linear((1, unit("Lab")), (-1, unit("Lb")))
    sub = linear((1, unit("La")), (1, unit("ab")), (-1, u), (-1, unit("Lab")))
    check(general == linear((2, t), (2, e), (4, mono_1), (4, mono_2), (4, sub)),
          "General symbolic certificate")
    coverage = linear(*zip(CLASSES["Coverage"][2], terms), (-5, w))
    check(coverage == linear((4, m), (4, v), (8, e), (2, conditional("P", "LR")),
                             (2, conditional("L", "ac")), (-6, h)),
          "Coverage symbolic certificate")
    print("Symbolic suffix identities and polymatroid certificate verified.")


def expansion(kind):
    k, m, multiplicities, printed = CLASSES[kind]
    prefix, edge = Counter(), Counter()
    active = Counter()
    total = 0
    for name, weight in zip(SUFFIXES, multiplicities):
        if not weight:
            continue
        for suffix in images(name):
            rest = "".join(v for v in VERTICES if v not in suffix)
            factor = weight * SCALE // (4 * factorial(len(rest)))
            for order in permutations(rest):
                full = "".join(order) + suffix
                total += factor
                active[suffix] += factor
                for v in order:
                    prefix[v] += factor
                for pair in EDGES:
                    edge[pair if full.index(pair[0]) < full.index(pair[1])
                         else pair[::-1]] += factor
    check(total == SCALE * k, "Total weight", kind)
    check(all(prefix[v] >= SCALE * m for v in VERTICES), "Prefix weight", kind)
    for pair in EDGES:
        check(edge[pair] + edge[pair[::-1]] == total, "Both orders", pair)
        check(min(edge[pair], edge[pair[::-1]]) >= SCALE * m,
              "Endpoint price probabilities", kind, pair)
    values = [prefix[v] for v in "PLa"] + [edge[e] for e in ("PQ", "PL", "Pa", "La", "ab")]
    for value, text in zip(values, printed):
        n, _, d = text.partition("/")
        check(value * int(d or 1) == SCALE * int(n), "Printed count", value, text)
    return active


def feature_score(suffix, feature):
    return sum(v in feature and NEIGHBORS[v].isdisjoint(feature.intersection(suffix[i + 1:]))
               for i, v in enumerate(suffix))


def check_features():
    for kind in CLASSES:
        active = expansion(kind)
        target = CLASSES[kind][1]
        for mask in range(256):
            feature = {v for i, v in enumerate(VERTICES) if (mask >> i) & 1}
            saving = sum(w * feature_score(s, feature) for s, w in active.items())
            check(saving >= target * SCALE * len(feature), "Feature saving", kind, feature)
    print("Both randomized lists verified, including all 256 possible unit features.")


def check_max_orders():
    # A maximum is a linear combination of indicators along its weight levels.
    # Such a level either omits a minimum vertex or contains every vertex.
    for minimum, orders in MAX_ORDERS.items():
        prefix, edge = Counter(), Counter()
        suffixes = []
        for order in orders:
            first, last = order.split("|")
            full = first + last
            check(sorted(full) == sorted(VERTICES), "Invalid permutation", order)
            prefix.update(first)
            suffixes.append(last)
            for pair in EDGES:
                edge[pair if full.index(pair[0]) < full.index(pair[1]) else pair[::-1]] += 1
        check(all(prefix[v] for v in VERTICES), "Prefix frequency", minimum)
        check(all(edge[e] and edge[e[::-1]] for e in EDGES), "Endpoint frequencies", minimum)
        for mask in range(256):
            feature = {v for i, v in enumerate(VERTICES) if (mask >> i) & 1}
            if minimum in feature and len(feature) != 8:
                continue
            check(sum(feature_score(s, feature) for s in suffixes) >= len(feature),
                  "Maximum level", minimum, feature)
    print("All three minimum-weight cases checked at every possible threshold.")


def example(coverage):
    # Bits 1,2 represent row marks.  Bits 4..32 represent cells, bit 64 is z.
    full = 127 if coverage else 63
    middle = 3 | (64 if coverage else 0)
    marks = {"P": full, "Q": full, "L": middle | 4 | 16, "R": middle | 8 | 32,
             "a": 1 | 4, "b": 1 | 8, "c": 2 | 16, "d": 2 | 32}

    def rank(s):
        if coverage:
            return s.bit_count()
        return (s & 3).bit_count() + min(3, (s & 60).bit_count())

    labels = [marks[i] & marks[j] for i, j in EDGES]
    expected = (16, 22) if coverage else (13, 18)
    h, m = rank(marks["P"]), rank(marks["L"])
    # Independent LP dual in quarter-units, strict on every proper nonempty subset.
    price = [4 * (h - m) if e == "PQ" else 2 * m - 3 if e[1] in COLUMNS
             else 2 if e in ("ab", "cd") else 3 for e in EDGES]
    check(sum(price) == expected[0] * 4, "Dual objective")
    for v in VERTICES:
        incident = [i for i, e in enumerate(EDGES) if v in e]
        for size in range(1, len(incident) + 1):
            for subset in combinations(incident, size):
                union = 0
                for i in subset:
                    union |= labels[i]
                slack = 4 * rank(union) - sum(price[i] for i in subset)
                if size == len(incident):
                    check(slack == 0 and union == marks[v], "Full-column equality", v)
                else:
                    check(slack > 0, "Strict dual bound", v, subset)

    optimum = 100
    for mask in range(1 << len(EDGES)):
        batches = dict.fromkeys(VERTICES, 0)
        for j, e in enumerate(EDGES):
            batches[e[(mask >> j) & 1]] |= labels[j]
        optimum = min(optimum, sum(rank(s) for s in batches.values()))
    check(optimum == expected[1], "Integral minimum", coverage, optimum)
    print(("Coverage" if coverage else "General") + " attaining instance",
          "LP", expected[0], "integral", optimum, "over all 32768 assignments.")


if __name__ == "__main__":
    compare_source()
    polynomial_identity()
    check_features()
    check_max_orders()
    example(True)
    example(False)
