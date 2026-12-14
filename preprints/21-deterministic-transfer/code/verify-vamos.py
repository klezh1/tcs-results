#!/usr/bin/env python3
"""Check both Vámos price certificates using exact integer arithmetic.

Run with Python 3. The default reads the manuscript in ../build.
A path to a TeX file containing both tables can also be supplied.
Only the standard library is needed.
"""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path
import re
import sys


def require(value, context):
    if not value:
        raise ValueError(context)


def read_table(source, label, widths):
    marker = r"\label{ob:" + label + "}"
    require(source.count(marker) == 1, ("table label", marker))
    prefix = source.split(marker)[0].rsplit(r"\begin{tabular}", 1)[-1]
    data = prefix.split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
    rows = []
    for line in data.split(r"\\"):
        if not line.strip():
            continue
        row = [cell.strip() for cell in line.split("&")]
        require(len(row) == len(widths), ("table row", row))
        for cell, width in zip(row, widths):
            regex = r"[0-4]{4}" if width == 4 else r"[0-9]+"
            require(re.fullmatch(regex, cell), ("malformed entry", cell))
        rows.append(row)
    return rows


def grouped_rank(mask):
    """Bit positions 0,1,2,3 denote the four Vámos pairs A,B,C,D."""
    if not mask:
        return 0
    if mask & (mask - 1) == 0:
        return 2
    return 3 if mask in (3, 5, 9, 6, 10) else 4


def canonical(word):
    orbit = []
    for images in permutations("123"):
        v = word.translate(str.maketrans("123", "".join(images)))
        orbit.append("".join(sorted(v[:2]) + sorted(v[2:])))
    return min(orbit)


def full_mask(word):
    return sum(1 << i for i, x in enumerate(word) if x == "4")


def support_mask(word):
    return sum(1 << i for i, x in enumerate(word) if x != "0")


def meet_join(u, v):
    meet = []
    join = []
    for x, y in zip(u, v):
        if x != y and x in "123" and y in "123":
            meet.append("0")
            join.append("4")
        else:
            meet.append(min(x, y))
            join.append(max(x, y))
    return "".join(meet), "".join(join)


def lower_certificate(rows):
    require(len(rows) == 15, "lower table must have 15 rows")
    coefficients = Counter()
    for weight, x, y, meet, join in rows:
        require(int(weight) > 0, "weights must be positive")
        require(meet_join(x, y) == (meet, join), ("incorrect meet or join", x, y))
        for word, sign in ((x, 1), (y, 1), (meet, -1), (join, -1)):
            coeff = sign * int(weight)
            rank = grouped_rank(full_mask(word))
            if rank == 4 or all(c in "04" for c in word):
                coefficients["constant"] += coeff * rank
            else:
                coefficients[canonical(word)] += coeff
    remaining = {k: v for k, v in coefficients.items() if v}
    require(remaining == {"1111": 12, "constant": -26}, remaining)
    return Fraction(3 * 26, 12)


def upper_certificate(rows):
    price = {}
    for row in rows:
        for key, value in zip(row[::2], row[1::2]):
            require(key == canonical(key) and key not in price, ("table key", key))
            price[key] = int(value)
    words = ["".join(w) for w in product("01234", repeat=4)]
    require(len(price) == 65 and set(price) == set(map(canonical, words)), "indices")
    w = {u: price[canonical(u)] for u in words}
    for u in words:
        full = grouped_rank(full_mask(u))
        supp = grouped_rank(support_mask(u))
        if all(x in "04" for x in u):
            require(w[u] == 12 * full, ("rectangle", u))
        require(w[u] >= 6 * (full + supp), ("threshold bound", u))
    least_slacks = [1000] * 3
    for u in words:
        for v in words:
            meet, join = meet_join(u, v)
            slacks = (w[u] - w[meet], w[join] - w[u], w[u] + w[v] - w[meet] - w[join])
            for i, s in enumerate(slacks):
                require(s >= 0, ("lattice inequality", u, v, i, s))
                least_slacks[i] = min(s, least_slacks[i])
    require(least_slacks == [0, 0, 0], least_slacks)
    return w


def natural_rank_checks(w):
    """Check all eight-element rectangles after the modular-lattice lift."""
    rank2 = {"0": 0, "1": 1, "2": 1, "3": 1, "4": 2}
    for mask in range(256):
        # Row pairs are the adjacent pairs of elements in 0,...,7.
        picked = [i // 2 for i in range(8) if mask >> i & 1]
        exceptional = mask in (15, 51, 195, 60, 204)
        expected = 3 if exceptional else min(4, len(picked))
        natural = min(grouped_rank(g) + sum(1 for j in picked if not g >> j & 1)
                      for g in range(16))
        lifted = min(z + 6 * sum(2 - rank2[u[j]] for j in picked)
                     for u, z in w.items())
        require(natural == expected and lifted == 12 * expected, ("natural rank", mask))
    total = 0
    for t in "123":
        def penalty(s):
            joined = t if s in ("0", t) else "4"
            return rank2[joined] - rank2[s]
        total += min(z + 12 * sum(penalty(s) for s in u) for u, z in w.items())
    return Fraction(total, 12)


def main():
    if len(sys.argv) == 2:
        source_file = Path(sys.argv[1])
    elif len(sys.argv) == 1:
        source_file = Path(__file__).resolve().parents[1] / "build" / "deterministic-submodular-hardness.tex"
    else:
        raise SystemExit("Usage: python3 verify-vamos.py [deterministic-submodular-hardness.tex]")
    source = source_file.read_text(encoding="utf-8")
    lower = lower_certificate(read_table(source, "certificate", (1, 4, 4, 4, 4)))
    w = upper_certificate(read_table(source, "attain", (4, 1) * 5))
    upper = natural_rank_checks(w)
    require(lower == upper == Fraction(13, 2), (lower, upper))
    print("Verified 15 weighted inequalities, 65 representatives, 390625 lattice pairs,")
    print("and all 256 Vámos subsets. Exact refinement cost", upper)
    print("Seed LP 6, seed integral optimum 8, refinement ratio", upper / 6)


if __name__ == "__main__":
    main()
