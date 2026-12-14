"""Check the finite certificates in fixed-menu-assignment.tex with integer arithmetic.

Run with Python 3.10 or newer.  No external packages or LP solver are used.
The tables are embedded here.  The source in ../build is compared with
the embedded tables before the proof checks.
"""

from collections import Counter
from itertools import permutations
from pathlib import Path
import re


LOWER = """1 S 000* 0011
3 S 000* 0012
6 S 000* 00*1
2 S 000* 0101
4 S 0101 0120
4 S 0101 2140
2 S 0101 2*00
4 S 010* 2142
2 S 0112 1012
2 S 012* 102*
2 S 0*00 1100
8 S 0*0* 1101
4 S 0*0* 1111
2 S 0*0* *10*
1 S 1111 112*
2 S 1111 **00
1 S 1112 2212
1 S 112* 11*3
4 S 124* 4*4*
4 S 1*02 *40*
2 S 1*0* **22
2 S 3*1* *3*2
3 P 1110 2202
1 P 1110 0022"""
UPPER = """0000 0
0007 48
0101 35
0107 61
0124 65
0125 78
0127 82
0303 70
0312 70
0700 48
0701 61
0707 72
0712 74
1100 35
1111 48
1117 74
1124 78
1135 90
1137 94
1203 70
1204 63
1207 74
1212 70
1214 76
1234 89
1244 82
1247 93
1302 70
1313 83
1700 61
1702 74
1711 74
1717 85
1724 87
3300 70
3311 83
7700 72
7711 85
7777 96"""
CORRECTION = 7

# Words have one digit per mark.  The bits 1, 2, 4 index the three cores.
# The extra symbol * also includes all auxiliary incidences of this mark.
DIGITS = "01234567*"
CORES = (1, 2, 4)
MARKS = (1, 2, 4, 8)
PAIRS = ((0, 1, 2, 3), (1, 0, 2, 3), (0, 1, 3, 2), (1, 0, 3, 2))


def check(condition, *detail):
    if not condition:
        raise ArithmeticError(detail)


def compare_manuscript():
    tex = Path(__file__).resolve().parents[1] / "build" / "fixed-menu-assignment.tex"
    if not tex.is_file():
        print("No adjacent manuscript. Using the embedded tables.")
        return
    body = tex.read_text(encoding="utf-8")

    def rows(name):
        section = body.split("% ex:" + name + " begin", 1)[1]
        section = section.split("% ex:" + name + " end", 1)[0]
        return re.sub(r"\\texttt\{([0-7*]{4})\}", r"\1", section)

    low = re.findall(
        r"(\d+)\s*&\s*([SP])\s*&\s*([0-7*]{4})\s*&\s*([0-7*]{4})",
        rows("lower"),
    )
    high = re.findall(r"([0-7]{4})\s*&\s*(\d+)", rows("upper"))
    check(Counter(low) == Counter(tuple(t.split()) for t in LOWER.splitlines()),
          "Table of lower inequalities differs from manuscript")
    check(Counter(high) == Counter(tuple(t.split()) for t in UPPER.splitlines()),
          "Table for the upper fee differs from manuscript")
    check(str(CORRECTION) + r"(v-h(\texttt{1111}))" in body, "Correction term")
    print("Both embedded tables agree with fixed-menu-assignment.tex.")


def rank(mask):
    """Grouped Vamos rank.  Bits 4, 8 are C, D."""
    if not mask:
        return 0
    return min(4, 1 + mask.bit_count() + int(mask == 12))


def orbit(word):
    for cols in permutations(CORES):
        cmap = [sum(cols[i] for i in range(3) if x & (1 << i))
                for x in range(8)] + [8]
        for labels in PAIRS:
            yield tuple(cmap[word[i]] for i in labels)


def word(text):
    return tuple(DIGITS.index(x) for x in text)


def canonical(x):
    return min(orbit(x))


def lower_certificate():
    """Symbolically sum S and P inequalities before substituting known ranks."""
    residual = Counter()
    for line in LOWER.splitlines():
        weight, kind, first, second = line.split()
        w = int(weight)
        x, y = word(first), word(second)
        union = tuple(8 if max(i, j) == 8 else i | j for i, j in zip(x, y))
        if kind == "S":
            meet = tuple(min(i, j) if max(i, j) == 8 else i & j
                         for i, j in zip(x, y))
            residual[canonical(x)] += w
            residual[canonical(y)] += w
            residual[canonical(union)] -= w
            residual[canonical(meet)] -= w
        else:
            check(kind == "P" and set(x) <= {0, 1} and set(y) <= {0, 2},
                  "Invalid separate-column inequality", line)
            residual["v"] += 2 * w
            residual["constant"] -= 4 * w
            residual[canonical(union)] += w
            residual[canonical(x)] -= w
            residual[canonical(y)] -= w
    residual["v"] += CORRECTION
    residual[canonical(word("1111"))] -= CORRECTION
    for state, coeff in list(residual.items()):
        if isinstance(state, str):
            continue
        stars = sum(bit for bit, digit in zip(MARKS, state) if digit == 8)
        if rank(stars) == 4 or set(state) <= {0, 8}:
            residual["constant"] += coeff * rank(stars)
            residual[state] = 0
    actual = {k: v for k, v in residual.items() if v}
    expected = {"v": 15, "constant": -8, canonical(word("1000")): -12,
                canonical(word("0010")): -12}
    check(actual == expected, "Lower certificate", actual)
    print("Exact lower certificate gives 15v - 12(s_A+s_C) - 8.")


def cells(marks, cores=7):
    return sum(cores << (3 * i) for i, bit in enumerate(MARKS) if marks & bit)


def present(s, full=False):
    return sum(bit for i, bit in enumerate(MARKS)
               if ((s >> (3 * i)) & 7) >= (7 if full else 1))


Q = [cells(15, bit) for bit in CORES]
ALL = cells(15)
EXPAND = [cells(k) for k in range(16)]


def check_polymatroid(values, n):
    """Elementary monotonicity and diminishing-returns inequalities."""
    check(len(values) == 1 << n and values[0] == 0, "Normalization")
    count = 0
    for s in range(1 << n):
        bits = ((1 << n) - 1) ^ s
        while bits:
            a = bits & -bits
            bits -= a
            check(values[s | a] >= values[s], "Monotonicity", n, s, a)
            count += 1
            tail = bits
            while tail:
                b = tail & -tail
                tail -= b
                check(values[s | a] + values[s | b] >= values[s] + values[s | a | b],
                      "Submodularity", n, s, a, b)
                count += 1
    return count


def upper_certificate():
    """Check the scaled fee b on all twelve-cell masks."""
    table = {}
    for line in UPPER.splitlines():
        pattern, price = line.split()
        for t in orbit(word(pattern)):
            bits = sum(d << (3 * i) for i, d in enumerate(t))
            check(table.setdefault(bits, int(price)) == int(price),
                  "Inconsistent orbit multiplicities", t)
    check(len(table) == 401, "Number of terms", len(table))
    values = [min(r + 22 * (s & ~w).bit_count() for w, r in table.items())
              for s in range(1 << 12)]
    count = check_polymatroid(values, 12)
    for k in range(16):
        check(values[EXPAND[k]] == 24 * rank(k), "Whole marks", k)
    for i in range(12):
        check(values[1 << i] == 22, "Singleton", i)
    for j, q in enumerate(Q):
        check(values[q] == 48, "One core", j)
        for u in Q[:j]:
            check(values[q | u] == 96, "Two cores", j, u)
    for s in range(1 << 12):
        all_three = rank(present(s, full=True))
        check(values[s] >= 11 * rank(present(s)) + 13 * all_three, "First bound", s)
        count += 1
        for q in Q:
            check(values[s | q] >= 48 + 12 * all_three, "Second bound", s, q)
            count += 1
    check(count == 108544, "Number of inequalities", count)
    print("All 108544 inequalities for the 401-term upper construction pass.")
    return values


def lifted_fee(base, penalty):
    """Compute the fee on twelve cells and four auxiliary bits in units of 1/24."""
    return [
        min(base[s | EXPAND[u]] + penalty * (d & ~u).bit_count() for u in range(16))
        for d in range(16) for s in range(1 << 12)
    ]


def lovasz24(masses):
    """Return 24 times the Lovasz rank for four masses expressed in 24ths."""
    prior = cost = 0
    for k in sorted(set(masses)):
        threshold = sum(b for b, value in zip(MARKS, masses) if value >= k)
        cost += (k - prior) * rank(threshold)
        prior = k
    return cost


def check_balance(fees, probability, scale):
    # Among incidence sets with image (s,d) the largest one includes each
    # individual cell in s, every auxiliary incidence in d, and all triangle
    # incidences whose whole core set Q_j lies in s. The image is unchanged.
    # By monotonicity of the Lovasz rank it suffices to check this largest set.
    for state, fee in enumerate(fees):
        s, d = state & ALL, state >> 12
        triangle = min(24, 12 * sum((s & q) == q for q in Q))
        seen = present(s)
        masses = [max(triangle, probability * bool(seen & bit)
                      + (24 - probability) * bool(d & bit)) for bit in MARKS]
        check(fee >= scale * lovasz24(masses), "Balance", state, probability)
    columns = Q + [bit << 12 for bit in MARKS]
    return sum(fees[m] for m in columns)


def outer_costs_and_blocks(first, second):
    # Each row stores (endpoints, marks, endpoint images in the 16-bit domain).
    edges = [((i, j), 15, (Q[i], Q[j])) for i in range(3) for j in range(i)]
    edges += [((i, 3 + e), bit, (cells(bit, CORES[i]), bit << 12))
              for i in range(3) for e, bit in enumerate(MARKS)]
    check(len({row[0] for row in edges}) == len(edges) == 15, "Distinct menus")
    lp_twice = 0
    for t in range(7):
        marks = [m for endpoints, m, _ in edges if t in endpoints]
        for subset in range(1, 1 << len(marks)):
            union = 0
            for i, m in enumerate(marks):
                if subset & (1 << i):
                    union |= m
            gap = 3 * rank(union) - 2 * subset.bit_count()
            if subset == (1 << len(marks)) - 1:
                check(gap == 0, "Full column price", t)
                lp_twice += rank(union)
            else:
                check(gap > 0, "Strict LP slack", t, subset)
    check(lp_twice == 20, "LP value")
    optimum = 100
    for bits in range(1 << 15):
        rows, whole = 0, 0
        assignment = [0] * 7
        for i, (ends, marks, images) in enumerate(edges):
            selected = (bits >> i) & 1
            if selected:
                rows |= marks
                whole |= images[0] | images[1]
            assignment[ends[selected]] |= marks
        check(first[whole] == second[whole] == 24 * rank(rows), "Whole blocks", bits)
        optimum = min(optimum, sum(rank(batch) for batch in assignment))
    check(optimum == 12, "Integral optimum", optimum)
    print("All 32768 whole-block sets and all 32768 integral assignments checked.")


def main():
    compare_manuscript()
    check_polymatroid([rank(i) for i in range(16)], 4)
    lower_certificate()
    base = upper_certificate()
    second_base = [8 * sum(rank(present(s & ~q)) for q in Q) for s in range(4096)]
    first = lifted_fee(base, 26)
    second = lifted_fee(second_base, 16)
    check_polymatroid(first, 16)
    check_polymatroid(second, 16)
    mixed = [4 * x + y for x, y in zip(first, second)]
    check(check_balance(first, 11, 1) == 24 * 31 // 3, "First price")
    check(check_balance(second, 16, 1) == 24 * 32 // 3, "Second price")
    check(check_balance(mixed, 12, 5) == 24 * 52, "Interpolated price")
    outer_costs_and_blocks(first, second)
    print("All checks pass. The four exact costs are 10 < 31/3 < 52/5 < 12.")


if __name__ == "__main__":
    main()
